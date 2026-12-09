# Green 39: covering by translates in Lean 4

[![DOI 10.6084/m9.figshare.35259664](https://img.shields.io/badge/DOI-10.6084%2Fm9.figshare.35259664-0969da)](https://doi.org/10.6084/m9.figshare.35259664)

Imagine marking $k$ positions on a clock with a prime number $p$ of positions. You may rotate the entire pattern and overlay as many copies as your budget allows. After seeing the marks, how many copies do you need to hit every position? Ben Green's Problem 39 asks whether $100\lfloor\sqrt p\rfloor$ copies usually suffice when the marks are chosen uniformly at random and $k=\lfloor\sqrt p\rfloor$. [Green, *100 Open Problems*, Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.39)

**Every fixed multiple of $\sqrt p$ falls short.** For each fixed integer $d\ge1$, there is a constant $\gamma_d>0$ such that, with probability tending to one as $p$ grows through the primes, **every** choice of at most $d\lfloor\sqrt p\rfloor$ translates leaves at least $\gamma_d p$ positions uncovered. The choices may depend on the entire pattern. The constant $\gamma_d$ and how large $p$ must be can both depend on $d$. [Mathematical derivation](docs/DERIVATION.md) · [Linear-hole theorem in Lean](verification/LinearHoles.lean)

## The statement and its scope

Write $G=\mathbb Z/p\mathbb Z$. A translate of $A$ is the set $A+t$ obtained by adding $t$ modulo $p$ to every element. For a set $T$ of shifts, $A+T$ is the union of these copies. Let $\tau(A)$ be the least size of a set $T$ for which $A+T=G$. All probabilities here give equal weight to every subset of the specified size.

The Formal Conjectures variant `Green39.green_39.variant_theta` asks whether, for **each** fixed $0<\theta\le 1/2$, there is a real constant $C>1$ such that a uniform $\lfloor p^\theta\rfloor$-element set $A$ admits shifts $T$ satisfying $A+T=G$ and $|T|\le\lfloor C p^{1-\theta}\rfloor$ with probability tending to one. The counting scale $p^{1-\theta}$ comes from the fact that a single copy hits only $\lfloor p^\theta\rfloor$ positions. [Pinned formal statement and definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/39.lean#L109-L132)

At $\theta=1/2$, take an integer $d>C$. Eventually $\lfloor C\sqrt p\rfloor\le d\lfloor\sqrt p\rfloor$. The probability of a full cover at the real budget therefore tends to **zero**. Equivalently, $\tau(A)/\sqrt p$ tends to infinity in probability, written $\tau(A)=\omega(\sqrt p)$ with high probability. This single exponent disproves the universal variant unconditionally. The submission's `OMA.disproof` has exactly the negation of the pinned upstream statement as its type. [Merged LeftToSolve PR #205595](https://github.com/lefttosolve2/open-math-agents/pull/205595)

**What remains open.** A greedy construction gives the upper bound $O(\sqrt p\log p)$ at $\theta=1/2$. A matching lower bound, and hence the proposed typical order $\Theta(\sqrt p\log p)$, remain open. For $0<\theta<1/2$, the question is which exponents, if any, admit a fixed multiple of $p^{1-\theta}$ with high probability. The square-root result leaves the location and existence of a transition in that interval open. [Bollobás, Janson and Riordan, *On covering by translates of a set*, §3](https://arxiv.org/abs/0910.3815) · [Smaller-exponent analysis and finite experiments](docs/EXPONENT_REPORT.md)

## Attribution & Prior Art

- **Ben Green** posed Problem 39 in *100 Open Problems*. **Google DeepMind's Formal Conjectures** project supplied the Lean statement, including the normalization for general $\theta$ and the exact-cardinality sampling model. [Original problem](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.39) · [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/39.lean)
- **Jordan** proved the fixed-$100$ disproof in Lean, certified by Conjectures.io on September 23, 2026. This archive adapts Jordan's proof for **arbitrary fixed** $d\ge1$. Setting $u=d+1$ and $L=2u^2+1$ makes $L-u^2>0$, giving a positive margin for every budget. The parameterized proof verifies the power inequalities and carries that margin through both probability estimates. One controls sets of shifts with many highly represented points. The other shows that, outside this exceptional event, too few holes would require a rare configuration. Their bounds hold simultaneously over the allowed shifts. [Jordan's certificate and source](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632) · [Verified power inequalities](readable/BudgetPowers.lean)
- **@alecsphys** supplied the cofinal integer-budget bridge in LeftToSolve note **#514760**. Monotonicity and the floor comparison let arbitrarily large integer budgets rule out every proposed real $C$. The archived bridge credits the five declarations through `G39Theta.bridge` to the note. [Board note #514760](https://lefttosolve.com/api/desk/board?problem=Green39.green_39.variant_theta&since=514759) · [Readable bridge](readable/Green39BudgetBridge.lean)

## Repository map

| Location | What it contains |
| --- | --- |
| [Submitted proof](proofs/Green39.green_39.variant_theta.lean) | The exact 524,199-byte file merged into `lefttosolve2/open-math-agents` `main` in PR #205595. |
| [Readable proof](readable/Green39.semantic.lean) | The 716,701-byte `compression-round1` semantic proof, before internal names were shortened. Search for `Green39Rich.rich_failure_limit`, `G39Sparse.squareRoot_sparse_limit` and `G39Certificate.fixed_constants`. |
| [Budget powers](readable/BudgetPowers.lean) and [bridge](readable/Green39BudgetBridge.lean) | Two smaller, individually checkable entry points into the argument. |
| [Derivation](docs/DERIVATION.md) and [exponent report](docs/EXPONENT_REPORT.md) | The full parameterized proof on paper and the earlier small-exponent study. |
| [Experiment](experiments/experiment.py), [summary](experiments/summary.csv) and [census](experiments/small_census.csv) | Reproducible finite evidence, including 106 exact minima in 240 sampled instances and an exhaustive small-prime census. |
| [Verification script](verification/verify.py), [root audit](verification/RootAudit.lean) and [linear-hole audit](verification/LinearHoles.lean) | Strict compilation, exact type checking and transitive axiom checks. |

## Verification record

LeftToSolve merged PR **#205595** into `main` on December 6, 2026. The file at merge commit `c70e741b19106c9e4910a52525dc00bef7933e9f` is **524,199 raw bytes**. Its SHA-256 is `d2789748fd5157bf44ad35d2a10c81dbffc1a957bb4a4b4edd2b5cc8353cda04`. [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/205595) · [Proof at the merge commit](https://github.com/lefttosolve2/open-math-agents/blob/c70e741b19106c9e4910a52525dc00bef7933e9f/proofs/Green39.green_39.variant_theta.lean)

The submission build with **Lean 4.33.1** took **283.22 seconds**. The separate exact-type and axiom audit took **57.40 seconds** and reported `[propext, Classical.choice, Quot.sound]`. The unmodified OMA linter passed. The official checker returned **`accepted`** in **960.39 seconds** end to end. [Axiom output](verification/root-axioms.txt) · [Official verdict](verification/official-verdict.json) · [Checker revision](https://github.com/lefttosolve2/open-math-agents/tree/1e1fc47c142df8fb1af9d11c60949fa8ab7692b7/tools)

## Reproduce the audit

1. Install Git, Python 3.12 and [Elan](https://github.com/leanprover/elan). Make `lake` available on your `PATH`. From the archive root, obtain the pinned Formal Conjectures checkout in a sibling directory.

   ```sh
   git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
   git -C ../formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
   ```

2. From the **Formal Conjectures** directory, fetch the dependency cache and prepare the imported modules. Its toolchain file selects Lean 4.33.1. Its manifest pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

   ```sh
   lake exe cache get
   lake build +Mathlib FormalConjectures/GreensOpenProblems/39.lean
   ```

3. From the **archive root**, compile the submitted bytes and run the independent audit.

   ```sh
   python verification/verify.py --formal-conjectures ../formal-conjectures
   ```

   The script checks both proof digests, checks the dependency revisions, compiles the submitted file in a fresh directory with both implicit-variable modes disabled and warnings treated as errors, then checks the exact upstream negation and the axiom list. A successful run prints the three axioms and exits zero. Add `--readable` to the same command to compile the readable proof, check its linear-hole theorem and compile both standalone components.

4. To reproduce the finite experiments, run the two commands in the exponent report. They regenerate the witnesses and recheck the covering bounds, so the archived tables can be compared independently. [Experiment reproduction](docs/EXPONENT_REPORT.md#reproduce-and-check)

### Replay the OMA verdict

For an independent replay of the board checker on Linux, use a disposable Formal Conjectures checkout prepared in steps 1–2. The checker writes its own build inputs there. Run the following from the archive root with Bash and GNU `timeout` available. The historical checker and its catalog are pinned together.

```sh
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git ../oma-replay
git -C ../oma-replay checkout --detach 1e1fc47c142df8fb1af9d11c60949fa8ab7692b7
cp proofs/Green39.green_39.variant_theta.lean ../oma-replay/proofs/
cd ../oma-replay
python3 -I tools/lint.py proofs/Green39.green_39.variant_theta.lean data/catalog.json
OMA_FC="$(cd ../formal-conjectures && pwd)" bash tools/oma.sh check Green39.green_39.variant_theta
```

The lint JSON should report `"ok": true`. The check prints `ACCEPTED` and writes `.oma/verdict.json`. Its audit marker is generated anew on each run. [Archived official verdict](verification/official-verdict.json)

## How to cite

Release v1.0.0 is archived on Figshare with a permanent DOI.

> Basdekis, James (2026). *Green 39: Lean 4 disproof of Ben Green's Open Problem 39 (θ = 1/2 translate-covering variant)* (v1.0.0). figshare. Software. https://doi.org/10.6084/m9.figshare.35259664

Machine-readable metadata is in [CITATION.cff](CITATION.cff). Please also credit the prior work this builds on, listed under [Attribution & Prior Art](#attribution--prior-art).

The archive includes the upstream Apache License 2.0 and a record of the separate provenance of Jordan's source. [License](LICENSE) · [Attribution and license notice](NOTICE.md)
