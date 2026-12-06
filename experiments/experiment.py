"""Exact-cardinality cyclic covering experiment. Python 3.12, standard library."""

import argparse
import bisect
import csv
import gzip
import hashlib
import itertools
import json
import math
import random
import statistics
from collections import Counter
from fractions import Fraction
from pathlib import Path


SEED = 39012026
THETAS = tuple(map(Fraction, ("1/4", "1/3", "2/5", "1/2")))
DESIGN = {17: 8, 31: 8, 47: 8, 73: 8, 127: 6, 257: 6, 1021: 6, 4093: 6, 16381: 4}
EXACT_P_MAX = 127
NODE_LIMIT = 12000  # Total across the budget decisions for one sample at p = 73 or 127.
SMALL_NODE_LIMIT = 30000  # The three unresolved p = 47 pilots needed at most 23548.
STARTS = 3


def derived_seed(p, theta, rep, purpose):
    key = f"{SEED}/{p}/{theta}/{rep}/{purpose}".encode("ascii")
    return int.from_bytes(hashlib.sha256(key).digest()[:8], "big")


def floor_scaled_power(p, exponent, factor=Fraction(1)):
    """Largest y with (y * denom(factor))**q <= numer(factor)**q * p**a."""
    a, q = exponent.as_integer_ratio()
    top = factor.numerator**q * p**a
    bottom = factor.denominator**q
    lo, hi = 0, 1
    while hi**q * bottom <= top:
        hi *= 2
    while hi - lo > 1:
        middle = (hi + lo) // 2
        if middle**q * bottom <= top:
            lo = middle
        else:
            hi = middle
    return lo


def cover_ok(p, points, centers):
    if len(centers) != len(set(centers)) or any(t < 0 or t >= p for t in centers):
        return False
    return len({(a + t) % p for a in points for t in centers}) == p


def fixed_interval_holes(p, points, length):
    gaps = [y - x for x, y in zip(points, points[1:] + [points[0] + p])]
    return sum(max(0, gap - length) for gap in gaps)


def greedy_cover(p, points, rng):
    """Maintain buckets of translates by their exact gain, then delete redundancies."""
    k = len(points)
    buckets = [[] for _ in range(k + 1)]
    buckets[k] = list(range(p))
    gain = [k] * p
    position = list(range(p))
    count = [0] * p
    selected = []
    best_gain = k
    while best_gain:
        if not buckets[best_gain]:
            best_gain -= 1
            continue
        t = rng.choice(buckets[best_gain])
        selected.append(t)
        for a in points:
            x = (t + a) % p
            count[x] += 1
            if count[x] > 1:
                continue
            for b in points:
                center = (x - b) % p
                old_gain = gain[center]
                old_bucket = buckets[old_gain]
                index = position[center]
                last = old_bucket[-1]
                old_bucket[index] = last
                position[last] = index
                old_bucket.pop()
                new_bucket = buckets[old_gain - 1]
                position[center] = len(new_bucket)
                new_bucket.append(center)
                gain[center] = old_gain - 1
    rng.shuffle(selected)
    retained = []
    for t in selected:
        translated = [(a + t) % p for a in points]
        if all(count[x] >= 2 for x in translated):
            for x in translated:
                count[x] -= 1
        else:
            retained.append(t)
    return sorted(retained)


def masks_for(p, points):
    columns = [sum(1 << ((t + a) % p) for a in points) for t in range(p)]
    rows = [sum(1 << ((x - a) % p) for a in points) for x in range(p)]
    return columns, rows


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class NodeLimit(Exception):
    pass


def decide(p, k, masks, budget, node_limit):
    """Exact search up to a deterministic node limit. Translate the first center to 0."""
    columns, rows = masks
    full = (1 << p) - 1
    nodes = 0

    def visit(holes, available, left):
        nonlocal nodes
        if nodes >= node_limit:
            raise NodeLimit
        nodes += 1
        if not holes:
            return []
        n = holes.bit_count()
        if n > left * k or not available:
            return None
        # All other slots can cover at most (left-1)*k of the current holes.
        need = max(1, n - (left - 1) * k)
        gains = {}
        eligible = 0
        for t in indices(available):
            gain = (columns[t] & holes).bit_count()
            if gain >= need:
                gains[t] = gain
                eligible |= 1 << t
        if sum(sorted(gains.values(), reverse=True)[:left]) < n:
            return None
        # Branch on the most constrained uncovered point. Disjoint option sets
        # for uncovered points also give an integer lower bound on slots needed.
        row_options = [rows[x] & eligible for x in indices(holes)]
        row_options.sort(key=int.bit_count)
        if row_options[0] == 0:
            return None
        used_options, packed = 0, 0
        for options in row_options:
            if not (options & used_options):
                packed += 1
                used_options |= options
                if packed > left:
                    return None
        for t in sorted(indices(row_options[0]), key=gains.get, reverse=True):
            eligible ^= 1 << t  # Partition by the first chosen option in this row.
            suffix = visit(holes & ~columns[t], eligible, left - 1)
            if suffix is not None:
                return [t] + suffix
        return None

    if budget <= 0:
        return "infeasible", [], nodes
    try:
        suffix = visit(full & ~columns[0], full ^ 1, budget - 1)
    except NodeLimit:
        return "node_limit", [], nodes
    if suffix is None:
        return "infeasible", [], nodes
    return "cover", sorted([0] + suffix), nodes


def solve_sample(p, theta, rep):
    k = floor_scaled_power(p, theta)
    sample_seed = derived_seed(p, theta, rep, "sample")
    points = sorted(random.Random(sample_seed).sample(range(p), k))
    rng = random.Random(derived_seed(p, theta, rep, "construction"))
    volume = (p + k - 1) // k
    if k <= 2:
        step = 1 if k == 1 else points[1] - points[0]
        centers = sorted((i * k * step - points[0]) % p for i in range(volume))
        source = "cycle"
    else:
        covers = [greedy_cover(p, points, rng) for _ in range(STARTS)]
        centers = min(covers, key=lambda cover: (len(cover), cover))
        source = "greedy"
    initial_ub = len(centers)
    lb = volume
    decisions, nodes = [], 0
    status = "volume_match" if lb == initial_ub else "not_searched"
    if lb < initial_ub and p <= EXACT_P_MAX:
        masks = masks_for(p, points)
        cap = SMALL_NODE_LIMIT if p <= 47 else NODE_LIMIT
        while lb < len(centers):
            answer, witness, visited = decide(p, k, masks, lb, cap - nodes)
            decisions.append(f"{lb}:{answer}:{visited}")
            nodes += visited
            if answer == "node_limit":
                status = answer
                break
            if answer == "cover":
                assert len(witness) == lb
                centers = witness
                source = "exact_search"
                break
            lb += 1
        if lb == len(centers):
            status = "search_exact"
    assert cover_ok(p, points, centers)
    scale = p ** float(1 - theta)
    log_scale = scale * math.log(p)
    budget_15 = floor_scaled_power(p, 1 - theta, Fraction(3, 2))
    budget_2 = floor_scaled_power(p, 1 - theta, Fraction(2))
    record = dict(p=p, theta=str(theta), rep=rep, k=k, sample_seed=sample_seed,
                  scale=f"{scale:.9f}", scale_log_p=f"{log_scale:.9f}",
                  floor_1p5_scale=budget_15, floor_2_scale=budget_2,
                  volume_lb=volume, certified_lb=lb, initial_ub=initial_ub,
                  verified_ub=len(centers), exact=lb if lb == len(centers) else "",
                  ub_source=source, search_status=status, nodes=nodes,
                  decisions="|".join(decisions), interval_holes_at_2=fixed_interval_holes(p, points, budget_2))
    witness = dict(p=p, theta=str(theta), rep=rep, A=points, T=centers)
    return record, witness


def write_rows(path, rows):
    with path.open("w", encoding="ascii", newline="") as stream:
        writer = csv.DictWriter(stream, list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summarize(rows):
    result = []
    for p in DESIGN:
        for theta in THETAS:
            group = [r for r in rows if int(r["p"]) == p and r["theta"] == str(theta)]
            k = int(group[0]["k"])
            lb = [int(r["certified_lb"]) for r in group]
            ub = [int(r["verified_ub"]) for r in group]
            scale = p ** float(1 - theta)
            log_scale = scale * math.log(p)
            status = Counter(r["search_status"] for r in group)
            result.append(dict(p=p, theta=str(theta), k=k, samples=len(group),
                scale=f"{scale:.5f}", scale_log_p=f"{log_scale:.5f}",
                budget_1p5=group[0]["floor_1p5_scale"], budget_2=group[0]["floor_2_scale"],
                exact=sum(l == u for l, u in zip(lb, ub)),
                node_limit=status["node_limit"], not_searched=status["not_searched"],
                median_lb=statistics.median(lb), median_ub=statistics.median(ub),
                median_ub_over_scale=f"{statistics.median(ub) / scale:.5f}",
                median_ub_over_logscale=f"{statistics.median(ub) / log_scale:.5f}",
                verified_within_2=sum(u <= int(group[0]["floor_2_scale"]) for u in ub),
                certified_over_2=sum(l > int(group[0]["floor_2_scale"]) for l in lb),
                fixed_interval_within_2=sum(int(r["interval_holes_at_2"]) == 0 for r in group)))
    return result


def small_census():
    """Exact distribution across all prescribed k-subsets at p=17 and 31."""
    records = []
    for p in (17, 31):
        sizes = sorted({floor_scaled_power(p, theta) for theta in THETAS})
        inverses = {d: pow(d, -1, p) for d in range(1, p)}
        for k in sizes:
            representatives = Counter()
            for rest in itertools.combinations(range(2, p), k - 2):
                points = (0, 1) + rest
                # Every affine orbit has a member containing 0 and 1.
                # Its normalized members are obtained by ordering two points.
                normalized = points
                for x, y in itertools.permutations(points, 2):
                    slope = inverses[(y - x) % p]
                    member = tuple(sorted(((a - x) * slope) % p for a in points))
                    normalized = min(normalized, member)
                representatives[normalized] += 1
            subsets_by_minimum, orbits_by_minimum = Counter(), Counter()
            for points, normalized_members in representatives.items():
                # Count ordered pairs in orbit members in two ways.
                weight, remainder = divmod(p * (p - 1) * normalized_members, k * (k - 1))
                assert remainder == 0
                masks = masks_for(p, points)
                for budget in range((p + k - 1) // k, p + 1):
                    status, witness, _ = decide(p, k, masks, budget, SMALL_NODE_LIMIT)
                    assert status != "node_limit"
                    if status == "cover":
                        assert len(witness) == budget and cover_ok(p, points, witness)
                        subsets_by_minimum[budget] += weight
                        orbits_by_minimum[budget] += 1
                        break
            assert sum(subsets_by_minimum.values()) == math.comb(p, k)
            for minimum, count in sorted(subsets_by_minimum.items()):
                records.append(dict(p=p, k=k, exact_minimum=minimum, subsets=count,
                                    affine_orbits=orbits_by_minimum[minimum], total_subsets=math.comb(p, k)))
    return records


def run(out):
    out.mkdir(parents=True, exist_ok=True)
    records = []
    with (out / "witnesses.jsonl.gz").open("wb") as raw:
        with gzip.GzipFile(fileobj=raw, filename="", mode="wb", mtime=0) as compressed:
            for p, count in DESIGN.items():
                assert all(p % d for d in range(2, math.isqrt(p) + 1)) and p >= 2
                for theta in THETAS:
                    for rep in range(1, count + 1):
                        record, witness = solve_sample(p, theta, rep)
                        records.append(record)
                        line = json.dumps(witness, separators=(",", ":")) + "\n"
                        compressed.write(line.encode("ascii"))
                print(f"p={p}  samples={count * len(THETAS)}", flush=True)
    write_rows(out / "results.csv", records)
    write_rows(out / "summary.csv", summarize(records))
    write_rows(out / "small_census.csv", small_census())
    print(f"Recorded {len(records)} samples. Status counts {dict(Counter(r['search_status'] for r in records))}")


def brute_decision(p, points, budget):
    # Independent enumeration of center sets, without anchoring or search prunes.
    columns = [sum(1 << ((a + t) % p) for a in points) for t in range(p)]
    full = (1 << p) - 1
    for center_set in itertools.combinations(columns, budget):
        union = 0
        for col in center_set:
            union |= col
        if union == full:
            return True
    return False


def verify(out):
    with (out / "results.csv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream))
    with gzip.open(out / "witnesses.jsonl.gz", "rt", encoding="ascii") as stream:
        witnesses = [json.loads(line) for line in stream]
    expected = [(p, str(theta), rep) for p, count in DESIGN.items() for theta in THETAS
                for rep in range(1, count + 1)]
    assert len(rows) == len(witnesses) == len(expected)
    replayed = brute_checked = 0
    for row, witness, key in zip(rows, witnesses, expected):
        p, theta_text, rep = key
        assert (int(row["p"]), row["theta"], int(row["rep"])) == key
        assert (witness["p"], witness["theta"], witness["rep"]) == key
        theta = Fraction(theta_text)
        points, centers = witness["A"], witness["T"]
        k = int(row["k"])
        num, den = theta.as_integer_ratio()
        assert k**den <= p**num < (k + 1)**den
        seed = derived_seed(p, theta, rep, "sample")
        assert seed == int(row["sample_seed"])
        assert points == sorted(random.Random(seed).sample(range(p), k))
        for factor, field in ((Fraction(3, 2), "floor_1p5_scale"), (Fraction(2), "floor_2_scale")):
            value = int(row[field])
            target = factor.numerator**den * p**(den - num)
            assert (value * factor.denominator)**den <= target < ((value + 1) * factor.denominator)**den
        ub, lb = int(row["verified_ub"]), (p + k - 1) // k
        assert lb == int(row["volume_lb"]) and ub == len(centers) <= int(row["initial_ub"])
        assert cover_ok(p, points, centers)
        scale = p ** float(1 - theta)
        assert row["scale"] == f"{scale:.9f}" and row["scale_log_p"] == f"{scale * math.log(p):.9f}"
        fixed_budget = int(row["floor_2_scale"])
        # Independently find each residue's preceding source on the oriented cycle.
        holes = sum((x - points[bisect.bisect_right(points, x) - 1]) % p >= fixed_budget for x in range(p))
        assert holes == int(row["interval_holes_at_2"])
        nodes = 0
        if row["decisions"]:
            masks = masks_for(p, points)
            cap = SMALL_NODE_LIMIT if p <= 47 else NODE_LIMIT
            for decision in row["decisions"].split("|"):
                budget, outcome, logged_nodes = decision.split(":")
                assert int(budget) == lb
                trial, solution, visited = decide(p, k, masks, lb, cap - nodes)
                assert trial == outcome and visited == int(logged_nodes)
                nodes += visited
                if trial == "infeasible":
                    lb += 1
                    replayed += 1
                if trial == "cover":
                    assert lb == len(solution) and cover_ok(p, points, solution)
        assert nodes == int(row["nodes"]) and lb == int(row["certified_lb"]) <= ub
        assert row["exact"] == (str(lb) if lb == ub else "")
        if p == 17:
            assert not brute_decision(p, points, lb - 1)
            brute_checked += 1
    with (out / "summary.csv").open(encoding="ascii", newline="") as stream:
        assert list(csv.DictReader(stream)) == [{k: str(v) for k, v in r.items()} for r in summarize(rows)]
    with (out / "small_census.csv").open(encoding="ascii", newline="") as stream:
        census = small_census()
        assert list(csv.DictReader(stream)) == [{k: str(v) for k, v in r.items()} for r in census]
    # Direct finite proportions from the pinned Green39 declaration.
    for p, k, budget, target in ((7, 4, 2, Fraction(3, 5)), (11, 3, 4, Fraction(1, 3)),
                                 (11, 4, 3, Fraction(1, 6))):
        successes = 0
        for points in itertools.combinations(range(p), k):
            masks = masks_for(p, points)
            status, witness, _ = decide(p, k, masks, budget, NODE_LIMIT)
            assert status != "node_limit"
            feasible = brute_decision(p, points, budget)
            assert feasible == (status == "cover")
            if feasible:
                assert len(witness) <= budget and cover_ok(p, points, witness)
                successes += 1
        assert Fraction(successes, math.comb(p, k)) == target
    print(f"Verified {len(rows)} samples and upper witnesses, replayed {replayed} infeasible budgets, "
          f"independently enumerated {brute_checked} lower endpoints at p=17 and all 530 benchmark sets. "
          f"Recalculated the census of {sum(r['subsets'] for r in census)} sets.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("run", "verify"))
    cli.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with assertions enabled (omit the -O flag).")
    (run if args.mode == "run" else verify)(args.out)
