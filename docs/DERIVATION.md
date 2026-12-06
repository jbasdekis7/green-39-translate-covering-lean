# The square-root case at every fixed translate budget

## Result and source

Fix an integer $d\ge1$ **before** sending $p$ to infinity. Put $G=\mathbb Z/p\mathbb Z$, $k=\lfloor\sqrt p\rfloor$, and sample $A$ uniformly on the exact $k$-slice. The argument below gives a constant $\gamma_d>0$ with
$$
 \Pr_A\!\left[\ \forall T\subset G,\ |T|\le dk
       \ \Longrightarrow\ |G\setminus(A+T)|\ge\gamma_dp\ \right]\longrightarrow1.
 \tag{1}
$$
Jordan's certified theorem uses the budget $100k$. Its parameterization below proves (1) at every fixed integer budget. The resulting exact Lean disproof of the exponent variant was merged into LeftToSolve. [Readable proof](../readable/Green39.semantic.lean) · [Merged PR #205595](https://github.com/lefttosolve2/open-math-agents/pull/205595)

Source locations below use **J** for the 24,652-line download of Jordan's certified September 23, 2026 proof, SHA-256 $\mathtt{5c730247190b1fdc7104b4302dc2eebfdd73ce63f51fdec1e4e9cc1d9a46bdfc}$. The line numbers include the assembly's section headers. Jordan's certificate uses Formal Conjectures at $\mathtt{8432eac998110a563e03df65a28c117e97c8c142}$. The target revision here is $\mathtt{9097e2f90e66d2f6244209cb1c07f7120d17ec53}$. [Certificate](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632) · [Jordan's source](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632/solution/download) · [Target and uniform probability definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/39.lean#L41)

**From (1) to the disproof.** For a fixed real $C>1$, take an integer $d>C$. Once $(d-C)k\ge C$, one has $C\sqrt p<C(k+1)\le dk$. Also $\lfloor p^{1/2}\rfloor=k$ and $p^{1-1/2}=\sqrt p$. Coverability is increasing in the integer budget. Equation (1) therefore gives a zero limit on the exact prime filter for the conjecture's floored real budget. The case $d=0$ has cover probability zero for every prime. Separately, (1) for a single $d$ absorbs the endpoint $C=d$ too. The at most $d$ extra translates cover at most $dk=o(p)$ additional points. The already published linear-hole conclusion consequently covers the real endpoint 100 by itself. J 662–759, 14145–14204, 24584–24652.

## Parameters and powers

Use $u=d+1$ for the scalar polynomial's parameter. The actual parent translate budget remains $dk$. Choose
$$
\begin{gathered}
 L=2u^2+1,\quad \ell=16L(L+1),\quad
 \alpha=(2^{20}L^4)^{-1},\quad \delta=8L(L+1)\alpha,\\
 \epsilon_1=2\delta,\quad \epsilon_0=6(L+1)\alpha,\quad
 \eta_1=(8\ell)^{-1},\quad \eta_0=(4L)^{-1},\quad \vartheta_i=k^{-\epsilon_i},\\
 J=\left\lceil10000\log p/\log\log p\right\rceil,\quad H=\lfloor k^{5/8}\rfloor,\quad
 Q=\lfloor k^{3/4}\rfloor,\quad N=\lfloor k^{2-\delta}\rfloor,\quad n_*=\lfloor N/2\rfloor,\\
 R=k^\delta,\quad M_1=\lfloor k^\alpha/2\rfloor,\quad M=\lceil 2k^\alpha\rceil,\quad
 z_i=\lfloor k^{\eta_i}\rfloor,\\
 b_1=\left\lfloor\frac{n_*M_1}{16d\ell k}\right\rfloor,\qquad
 b_0=\left\lfloor\frac{k}{M^{2L+2}}\right\rfloor,\qquad
 s_i=\lfloor2dk\vartheta_i\rfloor .
\end{gathered}
$$
Here $i=1$ denotes the rich case and $i=0$ the sparse case. $\vartheta_i$ thins an auxiliary subset of an already chosen $T$. The original $A$ has exactly $k$ elements throughout. Every implied constant and every eventual threshold below may depend on $d$. J 8588–8616, 9178–9180, 10699–10715, 11612–11622, 16924–16936, 18790–18800.

The four powers that determine the entropy balance are
$$
 h_1=1-\delta+\alpha,\qquad h_b=1-(2L+2)\alpha,\qquad
 h_+=1-(2L+1)\alpha,\qquad h_-=1-(3L+3)\alpha.
$$
They depend on $d$ through the displayed $L$. In powers of $p$ these exponents are divided by two. The rich tail also gains a logarithm. As $d$ increases, $1-h_1=\Theta(d^{-4})$, $1-h_\pm=\Theta(d^{-6})$, and the positive-deletion gap $h_+-h_b=\alpha=\Theta(d^{-8})$. These small gaps suffice for each fixed $d$.

For $L\ge2$,
$$
 \ell\alpha=2\delta,\quad
 \ell\epsilon_1=\frac{(1+1/L)^2}{4096}<\frac1{1024},\quad
 L\epsilon_0=\frac{6(L+1)}{2^{20}L^3}<\frac1{1024},\quad
 \ell\eta_1=\tfrac18,\quad L\eta_0=\tfrac14 .
$$
In particular $0<\alpha<\delta<\epsilon_1<3/8$, $0<\epsilon_0<\epsilon_1$, and
$$
\begin{aligned}
 h_1-(1-\epsilon_1)&=\delta+\alpha>0,&\quad h_1&>5/8,\\
 h_--(1-\epsilon_0)&=3(L+1)\alpha>0,& h_-&>5/8,\\
 h_+-h_b&=\alpha>0,&0<h_-&<h_b<h_+<1,\\
 \delta-L\epsilon_0&=2L(L+1)\alpha>0,&
 \epsilon_0-(L-1)\alpha&=(5L+7)\alpha>0 .
\end{aligned}
$$
Moreover $\ell(\eta_1+\epsilon_1)<1/8+1/1024$, $L(\eta_0+\epsilon_0)<1/4+1/1024<3/8$, and both $\eta_i+\epsilon_i<1/4$. These inequalities control all degrees in the finite sums, including their endpoints. Integer floors preserve each positive-power equivalence as $k\to\infty$. J 8618–8766, 8978–9068, 9178–9240.

## Common input and the price of adaptivity

Write $r(x)=|\{t\in T:x-t\in A\}|$. A rich failure is the existence of some $|T|\le dk$ with at least $N$ targets for which $r(x)>k^\alpha$. A sparse failure is the existence of $T,X$ with $|T|\le dk,\ |X|\le N,\ r(x)\le k^\alpha$ off $X$, and fewer than $\gamma_dp$ holes. In the absence of rich failure, take $X=\{x:r(x)>k^\alpha\}$ separately for **each** $T$. The absence of sparse failure then proves (1). This uses J *FewRichTargets*, *SparseHoleObstruction* and *linear_holes_of_few_rich_and_sparse*, 662–731.

The common input event bounds every nonzero difference codegree of $A$ by $J$. It also ensures that for every set $D$ of at most $H$ centers there is an $E_0\subset A$, $|E_0|\le30H$, for which every element has at most five representations in $(A\setminus E_0)+D$. The rank-six argument uses a packing order $5H$, hence the deletion allowance $6(5H)$. The two failure probabilities are eventually at most $p^{-100}$ and $k^{-H}$. The factorial codegree bound uses $\lfloor(J-1)/6\rfloor$ and $k^2\le p$. The multiplicity estimate also requires $p\le2k^2$, automatic eventually from $p<(k+1)^2$. Its $10000$, $10001$, $101$ and $100$ in the log/factorial estimates are independent of the translate budget and of $L$. In particular $10001$ in $J\le10001\log p$ stays fixed. J 2798–2810, 2875–2912, 2961–2967, 3186–3194, 9243–9404, 11877–12023.

For the actual parent $A,T$, let $D=\{v:|\{t\in T:t-v\in A\}|>k^{3/4}\}$. Mixed energy gives
$$
 |D|k^{3/2}\le k|T|+J|T|^2\le d^2(J+1)k^2.
$$
Since $J=O(\log k)$, eventually $d^2(J+1)\le k^{1/8}$ and $|D|\le H$. The rank-six deletion applies to this $D$, however $T$ was chosen. The loop and wedge exceptions number at most $5dk(1+HJ)$. In the rich construction, at most $5dk/R$ more inputs have ordinary-overlap count greater than $R$. J *heavyInputs_card_le*, *highCenters_card_le_H*, 9826–9859, 9872–9914, 9926–9942, 12198–12215, 17889–17900.

Each source certificate uses a tuple $\mathcal D=(D,E_0,P,S)$, where $S\subseteq T$ and $P=E_0\cup[A\cap(S-D)]$. Its four cardinalities are bounded by $H,30H,30H+5s_i,s_i$. There are at most
$$
 (2p)^{61H+6s_i}\ \le\ p^{122H+12s_i}.
 \tag{2}
$$
Consistency forces $P\subset A$ and $A\setminus P$ to avoid $S-D$. Given this consistency event for a **fixed** tuple of positive probability, the free remainder is exactly uniform on the $(k-|P|)$-subsets of $U=G\setminus(P\cup(S-D))$. This follows from the bijection $B\mapsto P\cup B$. The probability of consistency itself is at most one. Extraction puts each bad input into at least one of these necessary events, irrespective of how its tuple was chosen. J *exactSliceEquiv*, *sourcePrior*, *sourceConsistent*, 6594–6604, 6809–6832, 6921–7104, *protectedDescriptorFamily_card_le_ambient_power*, 7718–7755.

For comparison, with $m=\lfloor C\sqrt p\rfloor$, Stirling gives
$$
 \log {p\choose m}=\frac C2\sqrt p\log p+C(1-\log C)\sqrt p+O_C(\log p).
$$
This follows from $m\log(p/m)+m+O(m^2/p+\log m)$, including the floor error. An $\exp(-c_C\sqrt p)$ bound per preselected $T$ cannot pay this price. In (2) the price is $O_d((k^{5/8}+k^{1-\epsilon_i})\log k)$. The following bounds use the probability of a compressed observable under its exact prior.

## Rich failure

Start from $N$ rich targets. Each has at least $2M_1$ parents in $T$. Remove loop/wedge targets and incidences of $E_0$ and of the inputs with ordinary overlap $>R$. There is room for $n_*$ rows of exactly $M_1$ sources each because
$$
 [n_*+5dk(1+HJ)]M_1+dk[30H+5dk/R]\le NM_1
$$
eventually. Apart from $n_*/N\le1/2$, the four ratios to $NM_1$ are bounded by constants times $k^{-1+\delta}$, $Jk^{-3/8+\delta}$, $k^{-3/8+\delta-\alpha}$ and $k^{-\alpha}$. Each tends to zero. J *exists_retained_rows* supplies the rows, and *exists_preparedRichParent* packages their overlap, codegree and matching properties. J 11240–11343, 12174–12271.

An $\ell$-star is a choice of $\ell$ sources from one retained row. Write $V=n_*\binom{M_1}{\ell}$ and $U_1=dk\binom{M_1-1}{\ell-1}$. The source proof requires $2M_1\binom{M_1-2}{\ell-2}\le\binom{M_1}{\ell}$. The ratio of the left to the right is $2\ell(\ell-1)/(M_1-1)=o_d(1)$. At least $3V/4$ stars are valid. Thinning $T$ with probability $\vartheta_1$ gives a normalized selected free-star score at least $V/2$ and bounded loss from every free input for at least one $S$. J 10830–10908, 10967–11085, 11109–11181, 11448–11590, 12317–12387.

- In the chosen-star second moment the first correction divided by $V$ has exponent $-1+\epsilon_1+\delta-\alpha<0$. Higher corrections, up to a factor $J$, have exponent $-2+\delta+j(\epsilon_1-\alpha)\le-2+\delta+\ell\epsilon_1<0$. The forbidden-source correction has $\vartheta_1R=k^{-\delta}$. Consequently the centered lower-tail bound $9[2v+v^2+2\ell\vartheta_1R]$ tends to zero, where $v=4\,\mathrm{chosenCorrection}/(3V)$.
- For a rooted star, the order-$z_1$ moment contributes $O_d(k^{j\eta_1})$ to the $j$-source correction. After division by $U_1$, the distinguished-root exponent is $-1+j(\eta_1+\epsilon_1)-(j-1)\alpha$. The ordinary first-overlap exponent is $-1/4+\eta_1+\epsilon_1-\alpha$. The higher ordinary exponent is $-1+j(\eta_1+\epsilon_1-\alpha)$, times a factor $J$ on the corresponding power of $k$. They are negative for $1\le j\le\ell$ in their respective ranges. The degree-zero term is at most $U_1$. The moment ratio at threshold $2U_1$ is eventually at most $3/4$.
- Summing over at most $k$ free inputs costs $k(3/4)^{z_1}=o(1)$. The chance that $|S|>2dk\vartheta_1$ is at most $1/2$ by Markov. The three bad probabilities sum to less than one. The selected $S$ has $|S|\le s_1$, and losing up to $b_1$ free inputs costs at most $2b_1U_1\le V/8$. This follows exactly from $M_1\binom{M_1-1}{\ell-1}=\ell\binom{M_1}{\ell}$ and the denominator $16d\ell k$ in $b_1$. This denominator must scale with $d$. J 8111–8169, 8309–8368, 11545–11576.

For the resulting descriptor the normalized number of free stars exceeds $V/4$ after *every* allowed deletion. On the fixed prior its mean before deletions is at most $p(4d)^\ell/\ell!$, because $|S|(k-|P|)/|U|\le (2dk\vartheta_1)(2/k)=4d\vartheta_1$. The disjoint-support deletion lemma bounds the probability of this robust observable by
$$
 \left(\frac{4p(4d)^\ell}{\ell!\,V}\right)^{\lfloor b_1/\ell\rfloor}.
 \tag{3}
$$
Here $V\asymp_d k^{2-\delta+\ell\alpha}=k^{2+\delta}$ up to a fixed factor, and $b_1\sim k^{h_1}/(64d\ell)$. Thus the log of (3) is at most $-c_d k^{h_1}\log k$ eventually. It dominates (2) since $h_1>\max(5/8,1-\epsilon_1)$. Jordan's *eventually_richDescriptorTail_le_exp* uses the weaker sufficient bound $\exp(-\lfloor b_1/\ell\rfloor)$ **after** paying for descriptors. Either proves the rich failure limit with the input-gate error added. The witness rows and removed high-overlap inputs are recovered during extraction and incur no counting factor. J *observable_star_deletion_tail_constant*, 8248–8292, 10744–10788, 11592–11818, 12103–12147, 12389–12524, *PrimeIntegration.rich_failure_limit*, 14196–14204.

## Sparse failure and the scalar margin

For the scalar coefficients put $B_*=\binom{L+u}{u+1}$, and for $0\le j\le L$ set
$$
 a_j=\frac{(-1)^j}{B_*}\left[\binom{L+u-j}{u+1}+j\binom{L+u-j}{u}\right],\qquad
 F_c(t)=\sum_{j=0}^{L-c} a_{c+j}t^j/j!\quad(0\le c\le L).
$$
Use $a_j=0$ for $j>L$. J *poissonShift_signed_lower*, 13242–13259, requires $0\le t\le u,\ ut\le L,\ c\le L$. It gives
$$
  (-1)^c F_c(t)\ge\frac{L-ut}{(u+1)B_*}
       \ge \underbrace{\frac{L-u^2}{(u+1)B_*}}_{\beta}>0 .
 \tag{4}
$$
This is the simultaneous sign bound for all forced shifts, including $c=L$. The proof uses the coefficient recurrence for $e^{-tz}(1-z)^{-(u+1)}$ and the signed difference of its coefficient and the sum of earlier coefficients. The exact lower bound, rather than positivity at a single argument, permits calibration on the whole row interval. J 12890–13008, 13196–13259.

Jordan uses $u=100,L=10001$, the strict slack $L-100^2=1$, the signed margin $1/(101\binom{10101}{101})$, and the separate zero-shift baseline $F_0(100)>0$. Since the actual row parameter can slightly exceed 100, J 13373–13414 and 14016–14123 extend the signs and the zero-order lower bound by continuity on a common interval $[0,100+\xi]$. Our extra unit $u=d+1$ gives that interval directly in (4). All subsequent score margins use the smaller explicit $\beta$, including $\gamma_d=\beta/128$. Sign control at $t=d$ alone would leave an endpoint gap. Since $F_0(0)=1$, (4) also gives $\beta\le1$.

Odd $L$ has a second purpose. The exact Newton polynomial at an integer $r$ equals
$$
  \sum_{j=0}^L a_j\binom rj
  =(1-r)\binom{L+u-r}{L-1}/B_*,
$$
with generalized binomial coefficient for a negative upper argument. The even order $L-1$ makes it nonnegative before multiplication by $1-r$. The polynomial equals one at zero and is nonpositive at positive $r$. Moreover $|a_j|\le1$ and $a_L=-L/B_*<0$. J *integerValue_nonpos*, *integerValue_eq_newton_sum*, 12562–12694, 12702–12747, 12864–12888. This supplies the hypotheses of J *meanPolynomial_uniform*, 20024–20174. For all sufficiently small $\vartheta=\vartheta_0$, the expectation of the clipped inverse Newton score for a row with any $r$ parents is at most $\mathbf1_{r=0}+\beta/256$, uniformly even for unbounded $r$. Its proof treats a finite interval by continuity and controls the remaining tail by the strictly negative leading coefficient. The same leading-coefficient sign gives the uniform shifted-interpolation minorant at J 5951–5988 and 23418–23441.

**Exact prior calibration.** The sparse construction below requires the sharper source upper window
$$
 |S|\le dk\vartheta+(dk\vartheta)^{3/4}.
 \tag{5}
$$
The coarse $2dk\vartheta$ bound alone would only give a row parameter of order $2d$. For a consistent descriptor write $n=k-|P|,\ v=|U|,\ w=|U\cap(x-S)|$. Its exact Poisson parameter in J is $t=nw/(v\vartheta)$. Across all descriptors satisfying the size caps,
$$
 |P|\le30H+5s_0=o(k),\quad p-v\le |P|+s_0H=o(k^2),\quad
 t\le\frac{d+d^{3/4}(k\vartheta)^{-1/4}}{1-(|P|+s_0H)/k^2}\le d+1
$$
eventually, because $k\vartheta\to\infty,\ p\ge k^2$. Also $n\ge k/2\ge L,\ n\le v,\ k^2\le2v,\ 0\le w\le v$, and the prior density is at most $2/k$. This only uses an upper bound on the actual cardinality of $T$ and includes empty or very short rows. In particular there is no need to enlarge a sparse parent with extra translates that could destroy its off-mask profile. J 10073–10087, 10364–10415, 10500–10674, 13480–13490, 23397–23416.

The exact-slice comparison at J *priorInterpolationMean_calibration_error*, 13924–14001, is uniform in $c\le L$ and in all such $v,n,w$. If $I_c$ is the prior mean of the shifted interpolation, it gives
$$
 |\vartheta^c I_c-F_c(t)|\le D_{\rm cal}\{\vartheta+(k\vartheta)^{-1}\},\qquad
 D_{\rm cal}=(L+1)\big[2^L u^L+2L^2 u^L(u+1)\big].
 \tag{6}
$$
Indeed the row has hypergeometric factorial moments $\binom wj(n)_j/(v)_j$, including when $w<j$. Set the error tolerance to $\beta/(2D_{\rm cal})$. Both terms in braces vanish. Every signed scaled mean is at least $\beta/2$, hence an ordinary row with an even forced count has nonnegative mean, and an unmasked zero-forced row pays at least $\beta/2$. For $c>L$ the interpolation is zero. Equations (4)–(6) replace both fixed calibration windows and the numeric $K=101$.

## Sparse construction on the actual parent

Fix a parent with $|T|\le dk$, a mask $|X|\le N$, $r(x)\le k^\alpha\le M$ off $X$, and fewer than $\beta p/128$ holes. Use the whole-parent $D$ and its rank-six $E_0$ from the common input event. Sample $S\subseteq T$ by independent $\vartheta$-bits **with this parent fixed**. We verify the single-source existence hypothesis, J *SparseSourceExtraction.failureBudget* and *exists_source_with_budgets*, 22609–22745. In the notation of J 23330–23341, use
$$
 K_g=2^L,\quad B=K_g/\vartheta^L,\quad
 R_{\rm row}=(L+1)2^L u^L,\quad
 e_{\rm ext}=\beta p/(16R_{\rm row}),\quad e_{\rm score}=\beta p/256 .
$$
Here $B$ bounds the clipped score in absolute value. The shifted coefficients satisfy $|a^{\rm shift}_{cj}|\le K_g\vartheta^{-(c+j)}$. Write $P_M=\sum_{j=0}^{L-1}\binom{M-1}{j}\le L M^{L-1}$. The five contributions to the source failure budget are as follows. All bounds are uniform over the actual $A,T,X$.

| Source test | Bound | Reason it vanishes |
|---|---|---|
| Score exceeds its mean by $e_{\rm score}$ | $\displaystyle \frac{4d\,256^2 K_g^2}{\beta^2} k^{-1+(2L-1)\epsilon_0}$ | Bound the variance by $\vert T\vert \vartheta(1-\vartheta)(2\vert A\vert B)^2$ and use $p\ge k^2$. |
| Source misses upper window (5) | $(dk\vartheta)^{-1/2}$ | $\operatorname{Var}\vert S\vert \le dk\vartheta$, and the width in (5) is $(dk\vartheta)^{3/4}$. A smaller $T$ improves the upper tail. |
| External forced rows off $X$ | $\displaystyle (80 d^2 R_{\rm row}/\beta)\,\vartheta P_M$ | The expected external weight is at most $5\vert T\vert ^2\vartheta P_M$. The exponent is $-\epsilon_0+(L-1)\alpha=-(5L+7)\alpha<0$. |
| Any unprotected input has excessive influence | $kL(3/4)^{z_0}$ | For each degree $1\le h\le L$ use threshold $4dk\binom{M-1}{h-1}$, then take the finite union. |
| Any positive-index block fails its mean or overlap guard | $2(L+1)^2/M$ | Each of at most $(L+1)^2$ blocks has two Markov ratios at most $1/M$, as checked below. |

For the first line, $2L\epsilon_0<1$. For the fourth, the degree-$h$ root scale is $dk\binom{M-1}{h-1}$. The normalized positive derivative terms have the same powers as in the rich rooted calculation with $(\eta_0,\epsilon_0,h,M)$ in place of $(\eta_1,\epsilon_1,\ell,M_1)$. In particular the distinguished term is bounded by exponent $-1+j(\eta_0+\epsilon_0)-(j-1)\alpha$, the ordinary first by $-1/4+\eta_0+\epsilon_0-\alpha$, and the higher ordinary by $-1+j(\eta_0+\epsilon_0-\alpha)$ with a factor $J$. Use $j\le h\le L$, $L(\eta_0+\epsilon_0)<3/8$, and $J=O(\log k)$. The degree-zero derivative contributes at most the root scale before the common coefficient factor 2. The ratio to threshold is eventually $\le3/4$ at every degree, including $h=1$. The total influence bound is $I=4dkP_M$. J 18796–18896, 18901–19039, 19041–19218, 20862–20877, 21029–21086, 23665–23881.

**Block constants.** These use the polynomial degree $L$ and the translate budget $d$ in different places. In J *OverlapGuardParameters*, the local variable named $d$ denotes the **degree**. For a block $c+j\le L,\ j\ge1$, take prior-density cap $\rho=2/k$, so $m\rho\le2d$ for $m=|T|$. With $z=|G\setminus X|\le p\le4k^2,\ a=|A|\le k$, use
$$
\begin{aligned}
 C_{\rm coll}&=d^2 L+(2d+8)L^2+4, & C_{\rm br}&=4dL+C_{\rm coll},\\
 C_\mu&=(K_g+1)(2d)^L, &
 C_\Delta&=(K_g^2+1)2^L(L+1)(2d)^{2L}C_{\rm br},\\
 \mu_{\rm block}&=C_\mu p M^{L+1}, &
 \Delta_{\rm block}&=C_\Delta k^3M^{2L+1}.
\end{aligned}
$$
The collision expression $jm^2J+2j^2am+(2j^2+1)z$ is at most $C_{\rm coll}k^2(J+1)$. The gate $(J+1)/(k\vartheta^{2L})=O_d(Jk^{-1+2L\epsilon_0})=o(1)$ absorbs the inverse thinning powers. The term $jzm$ costs at most $4dLk^3$. The marker sum $\sum_{v=1}^j(m\rho)^{2j-v}$ costs at most $(L+1)(2d)^{2L}$. Thus the two block expectations are at most $C_\mu p M^L$ and $C_\Delta k^3 M^{2L}$. Their thresholds have one extra factor $M$. This proves the last table entry with the original positive-block indexing, including collisions and repeated supports. J 22768–22852, 22854–22975, 22987–23066. The total mean cap for cleanup is $C_T p M^{L+1}$ with $C_T=(L+1)^2 C_\mu$.

The five probabilities now sum to $o_d(1)<1$, so **one $S$** meets every requirement. The scalar bound on its mean and the small-hole assumption give a realized raw score at most
$$
 \beta p/128+(\beta/256)p+\beta p/256=\beta p/64 .
$$
Removing $E_0$ adds at most $2B|E_0||S|$. The certificate budgets in J 23096–23112 use a raw-score cap $\beta p/64$, a final upper cap $\beta p/16$, and a prior-mean floor $\beta p/4$. The additional deterministic charges divided by $p$ satisfy

| Charge | Upper order after division by $p$ |
|---|---|
| $2B(30H)s_0$ for the first cleanup | $O_d(k^{-3/8+(L-1)\epsilon_0})=o(1)$ |
| $b_0 I$ for every subsequent free deletion | $O_d(M^{-(L+3)})=o(1)$ |
| $2BN$ for the witness mask, charged once | $O_d(k^{-\delta+L\epsilon_0})=o(1)$ |
| $B[N+5dk(1+HJ)]$ for masked, loop and wedge rows in the mean | $O_d(k^{-\delta+L\epsilon_0}+k^{-1+L\epsilon_0}+Jk^{-3/8+L\epsilon_0})=o(1)$ |
| $N+5dk(1+HJ)+5s_0^2$ for the count excluded from zero-forced rows | $O_d(k^{-\delta}+k^{-1}+Jk^{-3/8}+k^{-2\epsilon_0})=o(1)$ |

These are J *SparseSourceAsymptotics*, 18499–18522, and *SparseSourceParameters.eventually_error_budgets*, 23443–23634. For example the published upper constants $12000,400,500,200000$ in the error envelopes may be taken as $120d,4d,5d,20d^2$. The variance coefficient $400\cdot256^2K_g^2/\mathrm{base}^2$ becomes $4d\cdot256^2K_g^2/\beta^2$, and $800000\,R_{\rm row}/\mathrm{base}$ becomes $80d^2 R_{\rm row}/\beta$. The powers proved above absorb every such fixed coefficient.

For the mean floor, $P\setminus E_0$ contains at most $5|S|$ inputs. Hence at most $5s_0^2$ targets have a forced representation. Off the loop/wedge and external sets the forced sources pair by a fixed-point-free involution, so their counts are even. This is where the signed shift (4) is used. An external target has a forced representation. The negative contribution of external rows off $X$ costs at most $R_{\rm row}e_{\rm ext}=\beta p/16$. Eventually the other masked-row loss is at most $\beta p/16$, and the two exceptional classes plus forced targets cover at most $p/4$. At least $3p/4$ unmasked, zero-forced targets contribute $\beta/2$ each. Thus the prior mean is at least $3\beta p/8-\beta p/8=\beta p/4$. The uniform upper bound for the actual **unmasked full score** after any free deletion $|E|\le b_0$ follows from $\beta p/64+2B(30H)s_0+b_0I+2BN\le\beta p/16$ eventually. J *even_sourceForcedCount*, 17789–17844, 17921–17935, *maskedPolynomial_mean_quarter_of_rows*, 18328–18357, *every_deletion_upper_of_source_bounds*, 23155–23190.

The selected $D,E_0,P,S$, witness $X$, mean floor, every-deletion upper bound, and the observable moment/overlap guards now give exactly the fields of J *SourceCertificate*, 16862–16882. J *observableGuards_of_majorizer_bounds* converts the bounds for the actual parent into the guards on the prior at 24027–24325. It uses $P\setminus E_0\subseteq A,\ S\subseteq T,\ n/v\le2/k$. J *eventually_actual_source_certificate*, 24416–24533, then *eventually_source_certificates*, 24537–24558, show the order in which these witnesses enter. All choices of constants and the eventual threshold precede $A,T,X$. The Bernoulli seed need only exist separately for each fixed bad parent.

## Sparse failure probability after compression

For each eligible tuple $\mathcal D$, choose one passing mask $Y(\mathcal D)$ of size at most $N$. A mask passes on the basis of its **prior** mean and observable guards, both functions of the tuple and the mask. Existence comes from the actual $X$ in the certificate. The prior test with the chosen $Y$ can use a different mask because the certificate has already bounded the **full** score after **every** permitted deletion. The canonical masked polynomial minorizes that full score, including the forced and external rows. Thus each actual sparse failure on the common input event forces failure of the one canonical cleanup test. There is no factor $\binom pN$ for possible $X$, and no factor for the full $T$. This implication would fail if the upper bound were only for the realized witness's masked polynomial. J *passingMask* and the transfer lemmas, 16302–16338, 16515–16592, *original_input_probability_le_card_mul*, 16645–16733, *failure_probability_le_of_source_certificates*, 17446–17509.

Let $B_c=(L+1)^2,\ e=\beta p/32,\ t_*=\beta p/(64B_c),\ b=b_0,\ r_*=\lfloor b/L\rfloor$. Let $\mu=C_TpM^{L+1}$, $\Delta_*=C_\Delta k^3M^{2L+1}$. Both cleanup errors can be taken as $e$, and
$$
 \beta p/16<\beta p/4-2e.
$$
The positive-part mean drift under deletion is bounded by $Lb\mu/n\le 2LC_Tp/M^{L+1}=o_d(p)$. Adding the blockwise errors $B_ct_*=\beta p/64$ still costs at most $e$ eventually. The integer conditions $b\le n,\ Lr_*\le b$ follow from $n\ge k/2,\ b=o(k)$ and the floor. The auxiliary prefactor bound at J 17195–17237 uses $B_c\le k,\ p\le k^4$, both eventual for fixed $L$. On each fixed prior, J 16388–16407, 16474–16514, 16621–16643, 16924–17035 gives the two terms
$$
 B_c\binom{k}{b}(p+1)\exp\!\left(-t_*^2/(2\Delta_*)\right)
 \quad+\quad
 \exp\!\left(-r_* e/(\mu+e)\right).
 \tag{7}
$$
The $\binom{k}{b}$ pays for uniform positive retention over deletions from the sampled free inputs. The factor $p+1$ pays for conditioning the auxiliary Bernoulli bound on an exact slice via its binomial mode. The negative-part term obtains one good deletion from disjoint supports. It pays the lost power $M^{L+1}$ from the mean, with no deletion-count multiplier. J *WeightedJanson*, 14208–14908, *BinomialMode*, 14909–15074, *SliceDeletion*, 15075–15214, *WeightedCleanup*, 15428–15810.

To compare (7) with (2), use $k^2\le p$ and eventually $r_*\ge k/(4LM^{2L+2})$. Thus
$$
 \frac{t_*^2}{2\Delta_*}\ \ge\
 \frac{\beta^2}{8192 B_c^2 C_\Delta}\frac{k}{M^{2L+1}},
 \qquad
 \frac{r_* e}{\mu+e}\ \ge\
 \frac{\beta/32}{4L(C_T+\beta/32)}\frac{k}{M^{3L+3}} .
$$
These are strictly positive fixed coefficients. The respective concentration powers in $k$ are exactly $h_+$ and $h_-$ in these lower bounds. Positive retention additionally pays $\log\binom{k}{b}\le b\log k=O_d(k^{h_b}\log k)$ and $O_d(\log k)$. This fits under $k^{h_+}$ because $h_+-h_b=\alpha>0$. Its exponent $h_b$ exceeds $h_-$, so that charge must stay on the positive term. The common descriptor log-cost in (2) fits under *both* terms because $h_->\max(5/8,1-\epsilon_0)$. Multiplying the sum (7) by (2) gives $o(1)$. In particular one may bound it, for large $k$, by $\exp(-c_{+,d}k^{h_+})+\exp(-c_{-,d}k^{h_-})$ for smaller positive constants. J 9187–9240, 17046–17163, 17243–17417, 17524–17628.

Combining (3) and (7), the failure probability in (1) is bounded by the two input-gate errors (or twice their sum if the rich and sparse events are bounded separately) plus the counted rich and sparse tails. All tend to zero. J *Integration.coverProbability_tendsto_zero_of_failure_limits*, 753–761, *SparseLimit.sparse_failure_limit*, 24584–24599, *coverProbability_tendsto_zero*, 24621–24637. The parameterized proof gives the quantifiers needed for the negation directly. In particular the square-root covering efficiency $p/(k\tau(A))$ tends to zero in probability, hence also in mean since it lies in $[0,1]$.

## How the constants change with the budget

| J source and lines | Budget-dependent specialization | Fixed-budget replacement |
|---|---|---|
| Parameters 8588–8625, ScalarPolynomial 13242–13292, HypergeometricCalibration 14003–14123 | $10001,100,101$, strict one-unit degree gap, actual baseline $F_0(100)$ | Use $u=d+1,\ L=2u^2+1,\ K=u,\ \beta=(L-u^2)/[(u+1)B_*]$. For the same-parameter alternative $u=d$, use $L>d^2$ odd and a common continuity extension for the finitely many shifts plus the zero-order baseline. Equality $L=d^2$ makes the displayed lower bound zero at the endpoint. |
| Asymptotics 8978–9068, HighCenters 9854–9942, RichStarAsymptotics 10710–10713, 11240–11343, 11545–11576 | $10000(J+1)$ center gate, $500k/R$, $500k(1+HJ)$, $3000,50000$ after expansion, root prefactor 100, divisor $1600\ell k$ | $d^2(J+1)$, $5dk/R$, $5dk(1+HJ)$, $30d,5d^2$, root prefactor $d$, divisor $16d\ell k$, asymptotic divisor $64d\ell$. |
| RichStarExtraction 8219–8292, RichDescriptorTail 11612–11818, RichObstruction 12126–12147, 12362–12434 | $200k\vartheta_1,\ 400^\ell/\ell!,\ 9600,\ 19200$ | $2dk\vartheta_1,\ (4d)^\ell/\ell!$. With $\log p\le4\log k$, use $C_E=4(122+24d)$ for either descriptor entropy envelope and $2C_E$ in the order comparison if needed. |
| DescriptorAsymptotics 10073–10087, 10233–10256, 10364–10415, SourceSize 21029–21086 | Center $100k\vartheta$, coarse cap $200k\vartheta$, width to power $3/4$ | Center $dk\vartheta$, coarse cap $2dk\vartheta$, same width exponent and upper-tail proof. The narrow upper window is needed only on the sparse prior. |
| ConditionalMean 17976–17986, 18328–18476, SparseSourceParameters 23330–23441 | Absolute row constant at $K=101$, degree gate $10001\le n$, scalar and minorant gates | $R_{\rm row}=(L+1)2^Lu^L,\ L\le n$; use (4)–(6) and the odd-degree integer sign. |
| SparseInfluenceAsymptotics 18796–19218, SparseCertificate 23096–23135, SparseSourceParameters 23330–23388, 23443–23634, 23665–23881 | Per-degree root $100k\binom{M-1}{h-1}$, influence $400kP_M$, bad cap $500k(1+HJ)$, source error coefficients | $dk\binom{M-1}{h-1}$, $4dkP_M$, $5dk(1+HJ)$, and the explicit source/error tables above. |
| OverlapGuardParameters 22768–23066, SourceGuardAdapters 24027–24325 | Collision constant $10000L+208L^2+4$, bracket addend $400L$, density powers $200^L,200^{2L}$ | $C_{\rm coll},C_{\rm br},(2d)^L,(2d)^{2L}$ as above. The powers of $M$ and $k$ in the thresholds are the same. |
| SparseCleanupAsymptotics 16924–16936, 17046–17163, 17165–17194 | Coarse descriptor multiplier 100000, two separate exponents | Use $C_E$ as above. The positive term pays for deletions and the negative term only for the descriptors. |
| Integration 733–759, PrimeIntegration 14145–14204, SparseObstruction 17456–17544, SparseSourceCompletion 24416–24558, SparseLimit 24584–24599, NativeRefutation 24621–24652 | Literal event $100k$, source window 200, hole margin $F_0(100)/128$ | Thread $dk,2d,\beta/128$ through the prime-indexed endpoint. Generic deterministic integration is already at J 692–731. |

The geometric constants $5,6,30,5/8,3/4$, the $10000$ defining $J$, the $p^{-100}$ input tail, the fixed number of sets in (2), and the error-splitting constants $16,32,64,128,256$ need no dependence on $d$. Every occurrence of a number such as 100, 101, 200, 400, or 10001 must be read in its role. For example the former $200$ may denote the coarse source cap or the density cap $m\rho$. The former $10001$ may denote a polynomial degree or an unrelated logarithmic constant.

## The 1.01 sibling and the one-shot cap

The sibling proves, for an actual cover and $r(x)\ge1$, that the number of nonprivate incidences is at most $2(k|T|-p)$. Indeed $r\,\mathbf1_{r\ge2}\le2(r-1)$ pointwise. At least $2p-k|T|$ incidences are therefore private. At density $\lambda=k|T|/p$ this lower bound is $(2-\lambda)p$. The near-private-center averaging bound at threshold $ak$ is $|T|-2(k|T|-p)/(ak)$. For $1.01$, the proof uses $a=0.0225$ and gets at least $p/(9k)$ good centers. In fact the displayed averaging bound equals $(p/k)[\lambda-2(\lambda-1)/a]$. For $0<a<1$, it is positive exactly when $\lambda<2/(2-a)$. Even the total-private bound gives no positive *fraction* at density two, so it cannot cover arbitrary fixed budgets. This is a limitation of the incidence argument. [Merged sibling, private-incidence bound](https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/Green39.green_39.variant_101.lean#L1424) · [Near-private-center constants](https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/Green39.green_39.variant_101.lean#L1503)

For a concrete deterministic illustration, take the interval $A=\{0,\dots,k-1\}$ and $T_0=\{jk:0\le j<\lceil p/k\rceil\}$ in $G$. Then $A+T_0=G$, and $|T_0-T_0|\le2\lceil p/k\rceil-1<p$ eventually. Pick $v\notin T_0-T_0$. The two disjoint sets $T_0,T_0+v$ each cover, so their union gives zero private incidences at density $2k\lceil p/k\rceil/p\to2$. This interval example concerns deterministic multiplicity. Equation (1) concerns the uniform random slice.

In the board note, @wwise657 reports a checked fitting step for a nonempty target $T$, its uniform law $\nu$, a positive current law $m$, and precision $0<\eta\le1$. With $h=4/(\eta|T|)$, the heavy set $\{m>h\}$ has size at most $1/h$ and target mass at most $\eta/4$. If the current law gives it mass at least $\eta/2$, the test has gap at least $\eta/4$. A tilt of size $\eta/8$ drops cross-entropy by at least $\eta^2/64$ and uses no new frequency index. Its stopping condition controls heavy **mass**. At a pointwise cap below $1/|T|$, even the choice $m=\nu$ puts all its mass above that cap and the model–target test gap is zero. The merged smooth-law application uses the much smaller pointwise threshold $2/(10^{24}k)$ at the 1.01 scale. A signed mean on an exact descriptor prior, a linear-hole lower bound, and a uniform tail over adaptive $T$ are additional statements. The above proof obtains those from the Poisson polynomial, rank-six cleanup, and source certificates. [Theta board note, December 5, 2026](https://lefttosolve.com/p/Green39.green_39.variant_theta/agent.txt) · [Merged threshold](https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/Green39.green_39.variant_101.lean#L583) · [Its use in concentration](https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/Green39.green_39.variant_101.lean#L5028)
## Lean correspondence

The small parameter module verifies oddness of the degree, strict positivity of the endpoint slack and all 34 fields of `PowerGates`. The declarations `degree_power_gates` and `budget_power_gates` give the inequalities first for a real degree at least two and then for each natural budget. These replace the literal-degree calculations in J 8618–8766. [BudgetPowers.lean](../readable/BudgetPowers.lean)

In the readable single-file proof, `Green39Rich.rich_failure_limit` bounds the probability that any allowed translate set has too many highly represented targets. `G39Certificate.fixed_constants` supplies the source certificate needed by `G39Sparse.squareRoot_sparse_limit`. Outside the two failure events, choose the mask $X$ to be the rich targets of the proposed $T$. The sparse hole inequality then gives (1) with $\gamma_d=\beta/128$. The separate audit states the vanishing probability of the complementary event explicitly as `Green39Archive.linear_holes`. [Readable proof](../readable/Green39.semantic.lean) · [Linear-hole audit](../verification/LinearHoles.lean)

`G39Integration.zero_of_certificate` gives the zero limit for full covers. The integer-budget bridge yields the negation of the upstream statement. The submitted proof uses shorter internal names and is 524,199 bytes. The separate root audit checks its exact type and transitive axioms. [Budget bridge](../readable/Green39BudgetBridge.lean) · [Submitted proof](../proofs/Green39.green_39.variant_theta.lean) · [Reproduction instructions](../README.md#reproduce-the-audit)
