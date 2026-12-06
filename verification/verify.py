"""Check the archived Green 39 proof against the pinned Formal Conjectures checkout."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proofs" / "Green39.green_39.variant_theta.lean"
READABLE = ROOT / "readable" / "Green39.semantic.lean"
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def check_bytes(path, size, digest):
    data = path.read_bytes()
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path.name} differs from the archived {size}-byte proof")
    print(f"{path.name}: {size:,} bytes, SHA-256 {digest}", flush=True)


def git_head(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True
    ).strip()


def lean_environment(checkout):
    if git_head(checkout) != FC_REV:
        raise ValueError(f"Formal Conjectures must be at {FC_REV}")
    if git_head(checkout / ".lake" / "packages" / "mathlib") != MATHLIB_REV:
        raise ValueError(f"mathlib must be at {MATHLIB_REV}")
    # Ask Lake for the platform's actual toolchain and module search paths.
    query = ("import json, os, shutil; print(json.dumps([shutil.which('lean'), "
             "{k: os.environ[k] for k in ('LEAN_PATH', 'PATH', 'LEAN_SYSROOT', "
             "'LD_LIBRARY_PATH', 'DYLD_LIBRARY_PATH') if k in os.environ}]))")
    raw = subprocess.check_output(["lake", "env", sys.executable, "-c", query], cwd=checkout)
    binary, settings = json.loads(raw)
    if not binary:
        raise ValueError("Lake could not locate lean")
    binary = (checkout / binary).resolve()
    for key in ("LEAN_PATH", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        if key in settings:
            paths = settings[key].split(os.pathsep)
            settings[key] = os.pathsep.join(str((checkout / p).resolve()) for p in paths if p)
    env = {**os.environ, **settings}
    version = subprocess.check_output([str(binary), "--version"], env=env, text=True).strip()
    if "version 4.33.1," not in version or LEAN_REV not in version:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    print(version, flush=True)
    return binary, env


def check_lean(binary, env, scratch, source, module, *, object_file=False, axiom_of=None):
    local_source = scratch / f"{module}.lean"
    shutil.copyfile(source, local_source)
    command = [str(binary), *STRICT]
    if object_file:
        command.extend(["-o", f"{module}.olean"])
    print(f"Checking {source.name}", flush=True)
    start = time.monotonic()
    result = subprocess.run(command + [local_source.name], cwd=scratch, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace")
    sys.stdout.buffer.write(result.stdout.encode("utf-8"))
    sys.stdout.flush()
    result.check_returncode()
    if axiom_of:
        expected = f"'{axiom_of}' depends on axioms: {AXIOMS}"
        if expected not in result.stdout.splitlines():
            raise ValueError(f"Missing expected axiom audit for {axiom_of}")
    print(f"Passed in {time.monotonic() - start:.1f} s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", required=True, type=Path,
                        help="prepared checkout at the revision in the README")
    parser.add_argument("--readable", action="store_true",
                        help="also check the readable proof, its linear-hole corollary and both components")
    args = parser.parse_args()
    check_bytes(PROOF, 524199, "d2789748fd5157bf44ad35d2a10c81dbffc1a957bb4a4b4edd2b5cc8353cda04")
    check_bytes(READABLE, 716701, "2c1b4b664f7253206824f174e4a9bcad97919ec15eaae7108d5ff122f5e783ec")
    binary, env = lean_environment(args.formal_conjectures.resolve())
    with tempfile.TemporaryDirectory(prefix="green39-") as directory:
        scratch = Path(directory)
        env["LEAN_PATH"] = os.pathsep.join([directory, env["LEAN_PATH"]])
        check_lean(binary, env, scratch, PROOF, "ExactRoot", object_file=True)
        check_lean(binary, env, scratch, ROOT / "verification/RootAudit.lean",
                   "RootAudit", axiom_of="OMA.disproof")
        if args.readable:
            check_lean(binary, env, scratch, READABLE, "ReadableRoot", object_file=True)
            check_lean(binary, env, scratch, ROOT / "verification/LinearHoles.lean",
                       "LinearHoles", axiom_of="Green39Archive.linear_holes")
            for module in ("BudgetPowers", "Green39BudgetBridge"):
                check_lean(binary, env, scratch, ROOT / "readable" / f"{module}.lean", module)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed: {error}")
