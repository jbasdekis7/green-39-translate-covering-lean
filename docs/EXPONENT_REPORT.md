# Green 39 — exponent ranges and exact finite covers

**This first-phase study compared routes to the exponent variant.** For every fixed $0<\theta<1/2$ and $C>1$, a uniformly sampled *translating set* fails against every source of the prescribed size with probability tending to one. Green's variant samples the *source* and then permits a choice of translates. In that direction the unconditioned expected number of covers diverges for every fixed $C>1$, even when counting only inclusion-minimal covers up to the budget. I found no smaller exponent with an all-budget disproof and no constant-factor positive theorem covering this range.

At $\theta=1/2$, Jordan's published linear-hole estimates give a further deduction. They exclude every $1<C<100/(1-\eta)$ for an explicit fixed $\eta>0$, including the exact floor at $C=100$. This is a finite extension of the known range. At this stage the outstanding quantifier was **every** fixed budget at one exponent. The subsequent parameterized proof settled that question at the square-root endpoint. [Full derivation](DERIVATION.md)

Write $G=\mathbb Z/p\mathbb Z$, $k=\lfloor p^\theta\rfloor$, $s=p^{1-\theta}$ and $m=\lfloor Cs\rfloor$. Let $\tau(A)$ be the minimum size of a set $T$ with $A+T=G$. Since $p/k=s(1+o(1))$, covering multiplicity $k\tau(A)/p$ and $\tau(A)/s$ are asymptotically equivalent. All finite budgets below use the actual floors. All logarithms are natural. [Pinned definition and target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/39.lean#L41) · [Green, problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20)

## What the covering theorems imply

| Result | Hypotheses and consequence here |
|---|---|
| Deterministic greedy cover | For any finite group of size $n$ and any nonempty $k$-set, each of the $u_j$ holes admits $k$ centers. Maximizing the next gain gives $u_{j+1}\le\lfloor u_j(1-k/n)\rfloor$ and at most $(n/k)H_k$ translates. The lower bound is $\lceil n/k\rceil$. At fixed positive $\theta$, the upper bound divided by $s$ is $\theta\log p+O(1)$. [Bollobás–Janson–Riordan, Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/0910.3815#page=5) |
| Typical logarithmic lower bound | BJR Theorem 4.7 takes fixed $0<\delta<1$, an ambient group of order $n$, and a subset of size $h\le n$. It requires $h/k\to\infty$ and $n\le k^{1+\delta/7}$. Most uniform $k$-subsets of that subset have multiplicity at least $(1-\delta)\log k$. Here $h=n=p$ meets the first requirement, while $p\ge k^2>k^{1+\delta/7}$ eventually. Theorem 4.1 constructs bad sets in groups of order $\lfloor k\log k\rfloor$. [BJR, Theorems 4.1 and 4.7](https://arxiv.org/pdf/0910.3815#page=8) |
| Positive result at fixed $k$ | For fixed $k$, efficiency $p/(k\tau)$ tends to one in probability in cyclic groups as their order grows. The proof uses a bound of order $(2D(k,\epsilon)+1)^k/p$ over bounded-coefficient relations in the prime case. There is no uniform polynomial-in-$k$ ambient range in this result. Question 7.4 asks about the transition. [BJR, Theorem 7.1 and Corollary 7.3](https://arxiv.org/pdf/0910.3815#page=20) |
| Coupon collector | For independent uniform $k$-subset coupons, coverage takes $(1+o(1))(p/k)\log p$ draws with high probability here. Theorem 3.6(i) assumes exchangeability under every permutation and maximum coupon size $M=o(\sqrt{p\log p})$. Here $M=k$ meets the size test. Corollary 3.5 instead assumes equal marginals bounded away from one and pairwise negative correlation. Conditional on $A$, independent shifts draw from only its cyclic orbit. Optimizing those shifts after observing $A$ gives a different minimum. [Falgas-Ravry, Larsson and Markström](https://arxiv.org/abs/1601.04455) |

Two direct checks clarify these hypotheses. First, fix an integer $r>1/\theta$. Eventually $\binom{k}{r}>p$, so two different $r$-subsets of **every** $A$ have equal sums. Cancelling their intersection gives a nonzero affine relation with coefficients in $\{-1,0,1\}$ and at most $2r$ nonzero terms. Thus the absence of the relations used in the fixed-$k$ argument is already impossible. Second, for a uniform random shift $u$ and a represented nonzero difference $y-x$, the probability that $u+A$ contains both $x$ and $y$ is at least $1/p>(k/p)^2$. The random-shift upper bound itself still works. After $j$ independent shifts the expected number of holes is $p(1-k/p)^j$, so $j\ge(p/k)(\log p+\omega(1))$ suffices with high probability.

A positive result at the logarithmic scale uses a predetermined interval $T=[0,t-1]$ with $t=\lceil(1+\epsilon)(p/k)\log k\rceil$, fixed $\epsilon>0$. Failure requires an occupied point followed by at least $t$ consecutive empty sites. Conditioning on the occupied point and summing over its $p$ possible locations bounds the failure probability by $k\exp(-(k-1)t/(p-1))=o(1)$. This uses the exact $k$-slice and retains the logarithm. The board records this argument and a matching lower threshold for a class of progression containers. [Theta board notes, @anywheredoor](https://lefttosolve.com/p/Green39.green_39.variant_theta/agent.txt)

## Fixed translates, fixed density and the reverse experiment

For a predetermined $m$-set $T$ and a uniform exact $k$-set $A$, the mean number of holes is

$$p\,\binom{p-m}{k}\big/\binom pk=(e^{-C}+o(1))p.$$

Indeed the single-point miss probability is the product of $1-m/(p-i)$ for $0\le i<k$. There is also a uniform probability bound. Sample $A$ initially by independent Bernoulli trials of density $q=k/p$. Each coordinate occurs in $m$ of the $p$ hit tests $A\cap(x-T)\ne\varnothing$. Newman's inequality, in the form given by BJR, bounds simultaneous success by $[1-(1-q)^m]^{p/m}$. The binomial size has a mode at $k$, so exact-cardinality conditioning costs at most $p+1$. Consequently

$$\Pr_k(A+T=G)\le(p+1)\exp\!\left[-\frac p m(1-k/p)^m\right].$$

In the target range the negative exponent has magnitude $(e^{-C}/C+o(1))k$. This excludes any predetermined family of $\exp(o(k))$ candidate sets of this size. For smaller sets one can pad to $m$. In particular, choosing the best progression after seeing $A$ still fails at constant budget if the choices are the at most $p(p-1)$ translations and dilations of an interval of length $m$. This directly tests the interval-after-dilation construction used in the proof for fixed $k$. [BJR, Remark 4.3](https://arxiv.org/pdf/0910.3815#page=10) · [BJR, Theorem A.2](https://arxiv.org/pdf/0910.3815#page=34)

Three substitutions in this bound locate the quantifier gap.

1. **Fixed source density.** For $k/p\to\alpha\in(0,1)$ and fixed translate budget $M$, the exponent has magnitude $\Omega_{\alpha,M}(p)$. Even multiplying by $\binom pM$ leaves a probability tending to zero. The dense-source argument works because the budget stays bounded.
2. **Growing source size on either side of $\sqrt p$.** For $k=o(p)$, $m\sim Cp/k$ and $k\to\infty$, enumerating all $T$ costs log-cardinality $(C+o(1))(p/k)\log k$. Newman's bound beats this cost if $k^2/(p\log k)\to\infty$, which includes every power $\theta>1/2$ below one. At $\theta=1/2$ the cost is larger by a logarithm. Below $1/2$ it is larger by a power as well. The square-root endpoint is the most favorable allowed exponent for this comparison.
3. **Reverse the roles.** For uniform $T$ of size $m$, apply the same inequality to each prescribed $k$-set $A$, and union over $A$. This gives

   $$\Pr_m(\exists A,\ |A|=k,\ A+T=G)\le(p+1)\binom pk\exp\!\left[-\frac pk(1-m/p)^k\right].$$

   For every fixed $\theta<1/2$, $\log\binom pk=O(k\log p)=o(p/k)$ and $(1-m/p)^k\to e^{-C}$. The displayed probability is at most $\exp[-(e^{-C}+o(1))p/k]$. For $\theta<1/8$, BJR 4.7 can also be applied with *sample size $m$*, choosing $\delta>7\theta/(1-\theta)$ below one. Both arguments bound the fraction of useful $T$. A rare $T$ can work for many $A$, and one such $T$ suffices for each source.

## Why the exact first moment diverges for every allowed exponent

Let $X_m(A)$ count all $m$-element covers of $A$. Fix the single source interval $I=[0,k-1]$. Put $b_j=\lfloor jp/m\rfloor$ for $0\le j\le m$, $d=\lfloor p/m\rfloor$, $D=\lceil p/m\rceil$, and $w=\min(d,k-D+1)$. Choose one center $t_j$ in each integer window $[b_j,b_j+w-1]$ for $0\le j<m$. Since $p/m\sim k/C$ and $C>1$, $w$ is a positive constant multiple of $k$ up to rounding. The windows are disjoint, and every cyclic gap between successive choices is at most $D+w-1\le k$. The translates of $I$ therefore cover $G$. The $w^m$ choices give distinct center sets.

The single event $A=I$, of probability $1/\binom pk$, now yields

$$\log\mathbb E_A X_m(A)\ \ge\ m\log w-\log\binom pk.$$

The two terms have leading orders $C\theta p^{1-\theta}\log p$ and $(1-\theta)p^\theta\log p$. At $\theta=1/2$ their difference is $((C-1)/2+o(1))\sqrt p\log p$. Below $1/2$ the first term dominates, and even $\log\mathbb E X_m/\log\binom pm\to1$. Thus **the actual sum of the fixed-$T$ probabilities diverges**. Sharpening those individual probabilities all the way to their exact values cannot make this union bound tend to zero.

**Removing redundant translates still leaves a divergent count.** Choose any fixed $1<c<\min(C,2)$ and repeat with $m'=\lfloor cs\rfloor$, replacing $w$ by $\min(d,k-D+1,2d-k)$ for that $m'$. The width is still $\Theta_c(k)$. Any two-step cyclic gap is at least $2d-(w-1)>k$. Deleting any center therefore uncovers a point. This constructs $w^{m'}$ inclusion-minimal covers with $m'\le m$, and the same expectation estimate applies with $c>1$. The exceptional interval alone can therefore dominate a witness count even as its sampling probability vanishes. A board note already used interval sources and padding for integer square-root budgets. The disjoint windows give the result for every real $C>1$ and for inclusion-minimal witnesses. [Earlier board argument, November 29 notes](https://lefttosolve.com/p/Green39.green_39.variant_theta/agent.txt)

The fixed-$T$ exponent also has the correct uniform order at a constant budget. Take $T=[0,m-1]$ and interchange $k$ and $m$ in the window construction. There are $k$ windows of width $\Theta_C(p/k)$. Choosing one source point per window guarantees coverage, giving probability at least $(c_Cp/k)^k/\binom pk\ge(c_C/e)^k$ for some $c_C>0$. A uniform upper bound $\exp[-\omega(k)]$ fails even for a predetermined interval.

## A square-root consequence of Jordan's linear-hole estimates

Take $k=\lfloor\sqrt p\rfloor$, $b=100k$, and $\gamma=$ `PrimeIntegration.holeMargin` $>0$. The source defines this as `HypergeometricCalibration.calibrationBase / 128`. The theorems `PrimeIntegration.rich_failure_limit` and `SparseLimit.sparse_failure_limit` put probability $1-o(1)$ on the intersection of their good events. On that intersection, `Integration.linear_holes_of_few_rich_and_sparse` gives at least $\gamma p$ holes **simultaneously for every** $S$ with $|S|\le b$. These are source-level deductions from Jordan's published artifact. This investigation did not recompile it. [Jordan's verification record](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632) · [Downloadable source, lines 692, 14151–14153, 14196 and 24586](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632/solution/download)

Set $\eta=\min(\gamma,1/2)$. On a good source, suppose a $t$-element $T$ covers. Then $t>b$. Assign one witnessing center in $T$ to each of the $p$ points, and sample a uniform $b$-subset $S$ of $T$. Each assigned center survives with probability $b/t$, so $\mathbb E|A+S|\ge pb/t$. Every such $S$ covers at most $(1-\eta)p$. It follows that

$$\tau(A)\ \ge\ \frac{100\lfloor\sqrt p\rfloor}{1-\eta}.$$

For each fixed $1<C<100/(1-\eta)$ the right side eventually exceeds $\lfloor C\sqrt p\rfloor$, so the coverable proportion tends to zero. In particular this resolves the real-floor distinction at $C=100$. The argument gives no arbitrarily large constant from this single fixed margin.

## Finite experiment

The experiment used CPython 3.12.10, master seed `39012026`, four exponents and nine primes. Each sample is a uniform draw without replacement from `range(p)` of exactly $\lfloor p^\theta\rfloor$ elements. Sample and construction seeds are derived separately from the cell and replicate. Integer power comparisons compute the source cardinality and the two recorded budgets $\lfloor1.5s\rfloor,\lfloor2s\rfloor$. Floating point is used only to display scales and ratios. The program also generates the per-sample bounds and the full set of cover witnesses. [Program](../experiments/experiment.py) · [All 36 cells](../experiments/summary.csv)

| Primes | Draws per exponent per prime | Exact minima / draws | Other outcomes |
|---|---:|---:|---|
| 17, 31, 47 | 8 | 96 / 96 | All three primes fully solved on the sample |
| 73 | 8 | 9 / 32 | 23 node limits |
| 127 | 6 | 1 / 24 | 23 node limits |
| 257, 1021, 4093 | 6 | 0 / 72 | Construction and volume bounds |
| 16381 | 4 | 0 / 16 | Construction and volume bounds |
| **Total** | | **106 / 240** | **46 node limits, 88 outside the exact-search grid** |

Every upper endpoint has a saved cover verified by summing all $a+t$ modulo $p$. A lower endpoint starts at $\lceil p/k\rceil$ and moves up only after exhaustive infeasibility at the previous budget. In 99 samples the search improved the volume bound. Exact search anchors one translate at zero by translation invariance. It branches on an uncovered point, exhausts all eligible centers hitting it, and uses capacity and disjoint sets of possible centers to prune. The cap across budget decisions was 30,000 nodes for $p\le47$ and 12,000 at $73,127$. A first pass with 12,000 nodes throughout left three cases at 47 unresolved. The final cap solved all three in at most 23,548 nodes each. No wall-clock timeout occurred. Outside the search grid, the construction used three greedy runs with random tie breaking and redundant-translate removal. Two-element sources use an exact cycle construction.

At $p=16381$, the table compares the two candidate scales directly. Medians are over four samples per row. $L$ and $U$ denote the certified lower and verified upper endpoints. A half-integer median averages the two central observations.

| $\theta$ | $k$ | $s$ | $s\log p$ | Median $L$ | Median $U$ | $U_{\rm med}/s$ | $U_{\rm med}/(s\log p)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1/4$ | 11 | 1,447.96 | 14,050.79 | 1,490 | 2,464 | 1.702 | 0.175 |
| $1/3$ | 25 | 645.00 | 6,259.01 | 656 | 1,291.5 | 2.002 | 0.206 |
| $2/5$ | 48 | 337.76 | 3,277.55 | 342 | 773.5 | 2.290 | 0.236 |
| $1/2$ | 127 | 127.99 | 1,241.98 | 129 | 358.5 | 2.801 | 0.289 |

At $\theta=1/2$, the median $U/s$ at $p=257,1021,4093,16381$ was respectively $1.747,2.097,2.438,2.801$. The same medians divided by $s\log p$ were $0.315,0.303,0.293,0.289$. Across **all 60** square-root samples a construction fit within $\lfloor3\sqrt p\rfloor$. Jordan's result nevertheless implies that this event has probability tending to zero. The data show how easily finite construction ratios can mislead about the limit.

For a direct comparison with predetermined translates, at $p=16381$ the interval of length $\lfloor2s\rfloor$ failed on all 16 samples. Adaptive constructions met the same budget on four of four $1/4$ samples and one of four $1/3$ samples. The remaining eleven cases at that budget have lower endpoints below the budget and upper endpoints above it. Their feasibility is unresolved.

**Exact census.** The same program enumerated the full distributions at $p=17,31$ for each distinct prescribed $k$. It solved 209 affine orbits representing 178,067 source sets, separate from the randomized sample. An orbit with $a$ normalized members containing both 0 and 1 has $p(p-1)a/[k(k-1)]$ members by counting ordered pairs. At $p=31$, $k=5$, the minima $7,8,9$ occur for respectively $5,115$, $91,140$, $73,656$ sets. Thus the exact proportion at $\lfloor1.5\sqrt{31}\rfloor=8$ is $115/203$. The independently calculated histogram agrees with the board's earlier square-root census. [Exact distributions](../experiments/small_census.csv) · [Board comparison](https://lefttosolve.com/p/Green39.green_39.variant_theta/agent.txt)

### Reproduce and check

From the archive root, run these commands with CPython 3.12 and the standard library. The first command creates the output directory and generates `summary.csv`, `small_census.csv`, `results.csv` and `witnesses.jsonl.gz`. The second reconstructs and checks the witnesses. Compare the two generated summary tables with the archived copies. [Summary](../experiments/summary.csv) · [Census](../experiments/small_census.csv)

```sh
python -B experiments/experiment.py run --out ../green39-experiment-output
python -B experiments/experiment.py verify --out ../green39-experiment-output
```

Verification checks all 240 sampled sources, floors, displayed scales and full-cover witnesses, counts the fixed interval's holes independently residue by residue, replays 160 infeasible budgets and recalculates the census. Independent enumeration without search pruning checks 32 lower endpoints at $p=17$ and all 530 sets in three finite examples from the pinned Green 39 source. The example proportions are $3/5$, $1/3$ and $1/6$.

## From the exponent study to the disproof

The study isolated a sufficient condition. For each fixed positive integer $d$, it would suffice to prove $\Pr(\tau(A)>d\lfloor\sqrt p\rfloor)\ge\epsilon_d>0$ along an unbounded prime subsequence. Taking $d>C$ absorbs the real floor eventually. The later proof establishes the stronger linear-hole estimate along all primes by controlling both bad events for translate sets chosen after sampling $A$. The finite experiments illustrate the behavior at small primes. [Parameterized derivation](DERIVATION.md) · [Readable Lean proof](../readable/Green39.semantic.lean)
