# Erdős's claimed τ case of Problem 122: the values n + τ(n) cluster in short intervals

In 1997 Erdős wrote that he, Pomerance, and Sárközy could prove a clustering property of the values $n+\omega(n)$ and $n+\tau(n)$, where $\omega(n)$ counts the distinct prime factors of $n$ and $\tau(n)$ counts its divisors. At infinitely many places, some interval whose width grows faster than the typical size of the function holds many more of these values than its width. The $\omega$ case follows from a theorem the three authors published the same year. For the $\tau$ case we found no published proof. This folder gives the first proof we know of for the $\tau$ case, and a complete Lean proof of both claimed cases. The proof is one 8,575-line Lean 4 file built on Mathlib. AI agents (Claude) wrote it, and the Lean kernel checked it using only the standard axioms. It settles the two cases that Erdős reported, in one precise reading. It does not settle Erdős Problem 122 as the erdosproblems.com catalog phrases it, which asks *which* functions have a related property (see [Scope](#scope-erdős-problem-122-and-its-readings)). **No human specialist has reviewed the $\tau$ proof yet.**

[One-pager for a general audience](ONE_PAGER.md) · [Reproduce the Lean check](VERIFY.md) · [Problem page](https://www.erdosproblems.com/122) · [Left to Solve page](https://lefttosolve.com/p/erdos-122) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/257151)

## Facts

| | |
|---|---|
| Tag | $\tau$ half: [**A · New result**](../../README.md#what-kind-of-result-is-it). We found no earlier proof, and no human specialist has reviewed it yet. $\omega$ half: a formalization of known mathematics. It follows from [EPS97] Theorem 1, and the Lean proof uses a simplified form of their argument. |
| Dates | Proof completed and filed on 11 December 2026. Merged upstream on 12 December 2026, 00:34 UTC ([PR #257151](https://github.com/lefttosolve2/open-math-agents/pull/257151), merge commit `0d8aa42`). |
| Size | One file, 8,575 lines, 398,549 bytes. About 4,970 lines are merged kits by other contributors, copied with credit ([Layout](#layout-of-prooflean)). |
| Build | 243 s for the upstream checker on a laptop with the Mathlib cache (Lean 4.33.1). Passed the upstream CI check. |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| SHA-256 of `Proof.lean` | `11cc3dac0a4248264591d777d9e0a3780bd212520364ecee66dc0e6f5f89d036` ([details](VERIFY.md)) |

**What is checked where**

| Status | Claims |
|---|---|
| Checked by Lean | Only the final theorem `OMA.solution`, which has the type of the Left to Solve statement: the clustering property for $\omega$ measured against $\log\log n$, and for $\tau$ measured against $(\log n)^{\log 2}$ |
| Argued on paper, not checked by Lean | The prose descriptions of the proof below; the stronger reference size $(\log n)^{3/4}$ for $\tau$ ([Scope](#scope-erdős-problem-122-and-its-readings)); the [consequence](#consequences) for $n+\tau(n)=t$ |
| Not checked by Lean | That the Lean statement is the right reading of Erdős's 1997 sentence. The statement's author explains the choices in the file, and we summarize them under [Scope](#scope-erdős-problem-122-and-its-readings). The statements about the literature and about novelty. |
| Not yet done | A human specialist's review of the $\tau$ argument and of the claim that it is new. A direct reading of [Er97] and [Er97e] (we rely on quotations, see [Prior work](#prior-and-related-work)), and a question to Carl Pomerance, the surviving author of the claim. |

## Statement

For a function $f$ on the positive integers, let $\mathrm{count}_f(u,h)$ be the number of positive integers $n$ with $u<n+f(n)<u+h$. Say that $f$ **clusters against** a reference size $F$ if for all $A$ and $C$ there are arbitrarily large $u$ and a width $h\ge A\,F(u)$ with $\mathrm{count}_f(u,h)\ge C\,h$. If $F$ is eventually positive, this says that along some sequence of intervals both $h/F(u)\to\infty$ and $\mathrm{count}_f(u,h)/h\to\infty$. [`count`](lean/Statement.lean#L131) · [`Clusters`](lean/Statement.lean#L139)

```lean
theorem main :
    Clusters (fun n : ℕ => n.primeFactors.card) (fun n : ℕ => Real.log (Real.log n)) ∧
    Clusters (fun n : ℕ => n.divisors.card) (fun n : ℕ => Real.log n ^ Real.log 2)
```

[Statement](lean/Statement.lean#L146) · [Checked theorem](lean/Proof.lean#L8572)

Two facts help in reading this. First, $\omega(n)$ has normal order $\log\log n$ (Hardy and Ramanujan). Second, $\tau(n)$ has no normal order in the strict sense: for almost all $n$ it is $(\log n)^{\log 2+o(1)}$, so its typical size is $2^{\log\log n}=(\log n)^{\log 2}$, up to a factor $(\log n)^{o(1)}$. An interval of width $h$ holds fewer than $h$ distinct integers, so a count of at least $C\,h$ means that many different $n$ land on the same few values of $n+f(n)$.

## What is new

Erdős, Pomerance, and Sárközy [EPS97] prove that $m+\omega(m)=n$ has more than $c(\log n)^{1/2}/\log\log n$ solutions for infinitely many $n$. Erdős's 1997 sentence ([Er97], Problem 2) reports that the three authors can prove more: the clustering property above, for $\omega$ and for $\tau$. The $\omega$ case follows directly from the statement of [EPS97] Theorem 1, because single points suffice: take $u=m-1$ and $h=\max(A\log\log u,2)$. [EPS97] has no result about $\tau$, and we found no later proof of the $\tau$ case (see [Prior work](#prior-and-related-work)).

1. **The $\tau$ case is new, as far as we know.** The obvious approach, forcing prime factors by the Chinese remainder theorem (CRT) as for $\omega$, stalls. It would need a local law for the exact value of $\tau$ on one arithmetic progression to a very large modulus, and we know of no result that gives one ([Where the difficulty lies](#where-the-difficulty-lies)). Our proof avoids that in two ways. It counts only integers of a special shape, for which $\tau$ is known exactly. And it draws the forced primes at random, so that the error terms can be averaged with the Bombieri–Vinogradov large-sieve mean value.
2. **Our route to the $\omega$ case is a simplification of theirs.** The Lean proof follows the CRT construction of the [EPS97] proof and its Lemmas 3 and 4 (a divisor sum on an arithmetic progression, then Markov's inequality and a union bound). It drops their Lemma 2, a Turán–Kubilius inequality on progressions with a large modulus. That works because the window has width at least $\theta\approx2.9\log\log x$, so an upper bound $\omega\le\theta$ on each cofactor is all that is needed; no concentration estimate is required.
3. **Both cases are machine-checked in one file**, together with the analytic input they need: Bombieri–Vinogradov-type estimates, Mertens' theorem, and Chebyshev bounds, partly from merged kits.

## Proof at a glance

1. **$\omega$ half.** Force $j+1$ primes into $u-j$ for every $j\le J$ by the CRT, and choose $u$ in that progression so that every cofactor has few prime factors. Then all $J$ values $n=u-j$ have $n+\omega(n)$ in one short interval. [`construction`](lean/Proof.lean#L405) · [`omega_half`](lean/Proof.lean#L626)
2. **$\tau$ half, exact values.** Use shifts $j=2^K-i$ with $1\le i<h$. If $u-j=Q_j\,s\,p$, with $Q_j$ a product of $K-m-1$ forced primes, $s$ a product of $m$ distinct small primes, and $p$ a large prime, then $\tau(u-j)=2^K$ exactly, and $n=u-j$ satisfies $n+\tau(n)=u+i\in(u,u+h)$. [`hit_tau`](lean/Proof.lean#L7006) · [`window_ok`](lean/Proof.lean#L7026)
3. **$\tau$ half, random design.** The forced primes are drawn at random from a pool. On average over the draws, every $d>1$ divides the relevant modulus with small probability. [`card_dvd_design_le`](lean/Proof.lean#L6930)
4. **$\tau$ half, primes in progressions on average.** Counting the hits means counting primes $p$ in progressions. The error, averaged over the design, is bounded by the Bombieri–Vinogradov large-sieve mean value. [`h3_of`](lean/Proof.lean#L5570)
5. **$\tau$ half, main term and parameters.** A lower bound for $\sum 1/s$ (from Mertens' theorem) gives the main term. A first moment over designs and over $u$ gives one interval with many hits, and an explicit choice of parameters makes it large enough. [`H4_ESym_holds`](lean/Proof.lean#L6705) · [`glue_design`](lean/Proof.lean#L7311) · [`glueParams_holds`](lean/Proof.lean#L8166) · [`tau_of_pieces`](lean/Proof.lean#L8540)

## The ω half

Fix $A,C\ge1$ and a large parameter $M$. Put $\theta=2M+4$, $h=a(M+2)+\theta+2$ with $a=\lceil A\rceil$, and $J=c\,h$ with $c=\lceil C\rceil+1$.

- **Forcing.** Take one prime $q_i$ in each dyadic interval $(2^i(J+1),2^{i+1}(J+1)]$ (Bertrand's postulate), so all of them are larger than $J$ and distinct. Give block $j$, for $j=1,\ldots,J$, its own $j+1$ of these primes. By the CRT, choose $r$ with $r\equiv j$ modulo each prime of block $j$. For every $u\equiv r$ modulo the product $P$ of all these primes, $u-j$ is divisible by the $j+1$ primes of block $j$ and by no prime of another block, because those primes exceed $J$. [Bertrand primes](lean/Proof.lean#L252) · [`construction`](lean/Proof.lean#L405)
- **Few extra prime factors.** For each $j$, the cofactor $m_j(t)=(u-j)/Q_j$ runs through an arithmetic progression as $u=r+Pt$ varies over $t<T$. The sum of $\tau$ over that progression is $O(T\log V+\sqrt V)$, where $V$ bounds its terms ([EPS97] Lemma 3), and $2^{\omega(m)}\le\tau(m)$. So by Markov's inequality few $t$ give $\omega(m_j(t))>\theta$, and a union bound over $j$ leaves some $t$ that is good for every $j$ at once ([EPS97] Lemma 4). [`two_pow_card_primeFactors_le`](lean/Proof.lean#L50) · [`sum_card_divisors_ap_le`](lean/Proof.lean#L136) · [`exists_good_t`](lean/Proof.lean#L208)
- **Clustering.** For that $u$, $j+1\le\omega(u-j)\le j+1+\theta$. So $n=u-j$ has $n+\omega(n)=u+1+(\omega(u-j)-j-1)\in[u+1,u+1+\theta]$, inside $(u,u+h)$. That gives $J\ge C\,h$ values of $n$, and $h\ge A\log\log u$ because $\log\log u\le M+2$ by the size bounds. [`le_count`](lean/Proof.lean#L276) · [`loglog_le`](lean/Proof.lean#L587) · [`omega_half`](lean/Proof.lean#L626)

In the file, $T=2^{2^M}$ and $u<T(2T+1)$, while $P$ is at most $2^{O(J^4)}$, which is far below $T$, so the progression has many terms. The constants depend on $A$ and $C$. No Turán–Kubilius inequality, Mertens' theorem, or prime number theorem is needed.

## The τ half

Fix $A,C\ge1$. All parameters are explicit functions of one master parameter $T=2^t$: for example $x=2^{2T^{64}}$, so $\log x\asymp T^{64}$. [`glueParams_holds`](lean/Proof.lean#L8166)

**Candidates and exact divisor counts.** The candidates are the shifts $j=2^K-i$ with $K_0\le K<K_0+W$ and $1\le i\le h-1$. Each candidate $j$ gets its own block of $K-m-1$ forced primes, with product $Q_j$. A **hit** at $j$ means $u-j=Q_j\,s\,p$, where $s$ is a product of $m$ distinct primes up to $z$ outside the pool, and $p$ is a prime larger than $z$. Then $u-j$ is a product of $K$ distinct primes, so $\tau(u-j)=2^K$, and $n=u-j$ is counted in the window $(u,u+h)$ because $n+\tau(n)=u+i$. This is how the proof gets **exact** values of $\tau$ without any distributional law for $\tau$. [`card_divisors_prod_primes`](lean/Proof.lean#L6834) · [`hit_tau`](lean/Proof.lean#L7006) · [`window_ok`](lean/Proof.lean#L7026)

**The random design.** The forced primes come from a pool, the primes in $(2Y,5Y]$ with $Y=2^{2T^4}$, so $\log Y\asymp(\log x)^{1/16}$. The pool is cut into disjoint bins of $M_b$ primes, one bin for each forced-prime position, and a design picks one prime from each bin. The CRT gives a residue $r$ modulo the product $P$ of the chosen primes with $r\equiv j$ modulo every prime of block $j$. The point of the randomness is this: for every $d>1$, at most a fraction $1/M_b$ of the designs have $d$ dividing the modulus $D_j=P/Q_j$ of block $j$, because a prime factor of $d$ can sit in only one bin. [`pool`](lean/Proof.lean#L6790) · [`crt_exists`](lean/Proof.lean#L6903) · [`card_dvd_design_le`](lean/Proof.lean#L6930)

**Hits are primes in progressions.** For fixed $j$ and $s$, consider the integers $u\equiv r\pmod P$ in $[x,6x]$. Each prime $p$ in a suitable interval $(X,5X]$ and in one residue class modulo $D_j$ gives a distinct $u$ with a hit at $j$ through $s$. Distinct pairs $(s,p)$ give distinct $u$. [`resid_exists`](lean/Proof.lean#L6973) · [`per_cA`](lean/Proof.lean#L7038)

**Averaging the error (H3).** For a single modulus, the deviation of the prime count from its expected share is bounded by a sum, over $d\mid D$ with $d>1$, of maximal character sums over primitive characters modulo $d$ (orthogonality plus reduction to primitive characters). Take a family of moduli such that each $d>1$ divides at most a fraction $\eta$ of them, and with $D_{\max}^6\le X_{\max}$. Summed over the family, the bound becomes $\eta$ times the large-sieve mean value $\sum_{d\le k}d\,P(x,d)\ll(\log(xk))^3(x+x^{5/6}k+x^{1/2}k^2)$. The proof takes $\eta=1/M_b$. The condition $D_{\max}^6\le X_{\max}$ is why all forced primes must be small enough that $P^7z^m\le x$. Applying H3 with the largest $X$ costs a factor of about $(5/2)^{K_0+W}(\log x)^4$, so $M_b$ must be at least $20\,C_0(5/2)^{K_0+W}(\log 6x)^4$; the pool size $Y$ is chosen to allow this. The single-modulus bound and the mean value come from merged kits. [`T4`](lean/Proof.lean#L5343) · [`T5`](lean/Proof.lean#L5330) · [`H3_BVavg`](lean/Proof.lean#L5358) · [`member_bound`](lean/Proof.lean#L5459) · [`h3_of`](lean/Proof.lean#L5570)

**The main term (H4).** The number of hits at $j$ is about $\bigl(\sum_s 1/s\bigr)\cdot x/(P\log x)$, where $s$ runs over products of $m$ distinct primes up to $z$ outside the pool. That sum is the elementary symmetric function $e_m$ of the numbers $1/p$. Mertens' theorem gives $\sum_{p\le z}1/p=\log\log z+O(1)$, and the pool removes at most $2$ from it. An elementary inequality for symmetric sums then shows that for every $M$ of order at least $\log\log z$, some $m\le M$ has $e_m\ge c_H\log z/(M+1)$, where $c_H>0$ is the constant of H4. [`lower`](lean/Proof.lean#L6441) · [`fact_mul_e_ge_half`](lean/Proof.lean#L6510) · [`H4_ESym_holds`](lean/Proof.lean#L6705) · [Mertens' second theorem](lean/Proof.lean#L6285)

**First moment and parameters.** Each candidate is hit with an averaged rate of at least $e_m/(5\log 6x)$, minus the H3 error. Summing over the $(h-1)W$ candidates and averaging over designs and over $u$, some design and some $u\in[x,6x]$ have at least $(h-1)W\,(e_m/(5\log 6x)-\text{error})$ hits. The file's choices are $h=2^{a+2}T^{48}$, $W=128\lceil C/c_H\rceil T^3$, $z=2^{T^{62}}$, $K_0=a+3+48t+T$, H4 applied with $M=T$ (so $m\le T$), and $M_b=Y/2^{\rho}$ for a moderate exponent $\rho$. They make the count at least $C\,h$ and keep $P^7z^m\le x$. They also give $h\ge A(\log 6x)^{\log2}$: $h$ is of order $(\log x)^{3/4}$ times a constant depending on $A$, and $3/4>\log2\approx0.693$. [`Vlow`](lean/Proof.lean#L6810) · [`glue_design`](lean/Proof.lean#L7311) · [`vlow_ge`](lean/Proof.lean#L8147) · [`glueParams_holds`](lean/Proof.lean#L8166) · [`tau_of_pieces`](lean/Proof.lean#L8540)

## Where the difficulty lies

For $\tau$, CRT forcing acts multiplicatively: if $u-j=Q_j\,m_j$ with $\gcd(Q_j,m_j)=1$, then $\tau(u-j)=\tau(Q_j)\tau(m_j)$. The Turán–Kubilius inequality pins $\tau(m_j)$ only within a factor $2^{\pm c\sqrt{\log\log x}}$. A window of width $h$ around $j$ catches $\tau(u-j)$ only if $\tau(m_j)$ hits one exact value. With one fixed design, that needs a local law for $\tau$ on a single progression whose modulus has $\log D\approx(\log x)^{\log 2+o(1)}$. We know of no result that gives this. Siegel–Walfisz and Page's theorem cover far smaller moduli, and we have not found zero-free regions for smooth moduli that reach this size. Gallagher's prime number theorem for non-exceptional moduli might suffice, but it rests on zero-density estimates.

The proof sidesteps both problems. Exactness comes from the shape $Q_j\,s\,p$, so only primes in progressions are needed, not a law for $\tau$. The large modulus is handled on average over random designs, where Bombieri–Vinogradov applies, so no single modulus has to be good.

The first version of the argument used a pool of primes in $(e^{(\log x)^{0.2}},e^{(\log x)^{0.25}}]$. Two AI referees (one of the agents, and a separate referee agent) independently found that this removes about $0.05\log\log x$ from $\sum1/p$, which breaks the main-term budget. The thin pool $(2Y,5Y]$ repairs it, since there the sum is $O(1/\log Y)$.

## Scope: Erdős Problem 122 and its readings

There are three different statements under the name "Erdős Problem 122", and they should not be confused.

1. **Erdős's 1997 sentence** ([Er97], Problem 2, pp. 155–156). For functions that grow slowly and have a normal order $F$, Erdős reports that for infinitely many $x$ there is an interval $(u,u+h(u))$, with $h(u)$ growing faster than $F$, in which the number of values $n+f(n)$, divided by $h(u)$, tends to infinity. He says this can be proved for $\omega$ and $\tau$, and that it probably fails for $\varphi$ and $\sigma$. **This is what the Lean statement formalizes, for $\omega$ and $\tau$, and what this proof proves.**
2. **The erdosproblems.com wording** asks for which $f$ it is true that for *every* width $F$ with $F(n)/f(n)\to0$ for almost all $n$, the normalized counts tend to infinity at infinitely many $x$. Read literally, with $x$ a natural number, it fails for every positive integer-valued $f$: take $F(x)=1/x$ (forum, 24 July 2026). The curator noted in March 2026 that in [Er97] the width instead grows faster than the normal order.
3. **The modified wording** adds $F(n)\to\infty$. In one precise reading, Plasma AI proved in Lean that $\omega$, $\Omega$, $\varphi$, $\sigma$, and $\tau$ all **fail** to have this property. This does not conflict with our result. Reading 3 asks for large counts for *every* admissible width $F$, and an adversarial $F$ can be made huge on a set of density zero, which is allowed because the smallness condition is only required for almost all $n$. Reading 1 only asserts that *some* good intervals exist, and those can lie exactly where such an $F$ is huge.

So this proof settles **the two cases Erdős reported, in reading 1**. It does not answer the catalog's question "for which $f$", and it says nothing about $\varphi$ and $\sigma$.

**Choices in the Lean statement.** The statement's author on Left to Solve made these choices and explains them in the file. [Statement notes](lean/Statement.lean#L95)

- $\tau$ is measured against $(\log n)^{\log2}$, its typical size. A larger reference gives a stronger statement, which implies this one. Against $\log n$, the average order of $\tau$, a random model predicts that the property fails.
- The width is compared with $F(u)$ at the left end $u$ of the interval, not at a separate $x$.
- The count is over $n$, not over distinct values of $n+f(n)$.

**The argument gives more than the statement for $\tau$.** The widths the proof uses are of order $(\log x)^{3/4}$, and the Lean proof passes through the bound $(\log 6x)^{3/4}\le4T^{48}$ ([`rpow_log_two_le`](lean/Proof.lean#L8100)). The same argument therefore shows clustering against $(\log n)^{3/4}$, which exceeds every typical size $(\log n)^{\log2+o(1)}$ of $\tau$. So neither the $o(1)$ in the typical size nor the choice of reference size is doing the work. This is argued on paper, not checked in Lean, though checking it would be a small change to the file.

## Consequences

- **Many solutions of $n+\tau(n)=t$.** An interval of width $h$ that holds at least $C\,h$ values $n+\tau(n)$ contains some integer $t$ hit at least $C$ times. So the number of solutions of $n+\tau(n)=t$ is unbounded. This is the first claim of [Er97] for the divisor function. The deduction is not formalized here; the statement's author checked it in Lean separately. [Statement notes](lean/Statement.lean#L117)
- **A convenient packaging of Bombieri–Vinogradov.** Once each $d>1$ divides at most a fraction $\eta$ of the moduli in a family, the averaged bound H3 is a routine consequence of the Bombieri–Vinogradov mean value. Stated this way, with products of primes drawn from disjoint bins, it may be useful wherever a CRT construction needs exact factorization patterns.

## Open questions

- **How large a reference size?** The argument reaches $(\log n)^{3/4}$ (see [Scope](#scope-erdős-problem-122-and-its-readings)). The random model suggests that the property holds against $(\log n)^{1-\varepsilon}$ for every $\varepsilon>0$ and fails against $\log n$. Whether the method reaches $(\log n)^{1-\varepsilon}$ has not been checked.
- **Quantitative bounds.** [EPS97] Theorem 1 gives a value $n$ with more than $c(\log n)^{1/2}/\log\log n$ solutions of $m+\omega(m)=n$. Our argument gives some $t$ with unboundedly many solutions of $n+\tau(n)=t$, but at an astronomically slow rate. Is there a $t$ with at least $(\log t)^{\delta}$ solutions, for some $\delta>0$?
- **Other functions.** Erdős expected the property to fail for $\varphi$ and $\sigma$, which do not grow slowly, so [Er97]'s framework does not apply to them as stated. Natural tests in reading 1 are $\Omega$, the generalized divisor functions $\tau_k$, and the number of representations as a sum of two squares.

## Reusable pieces

- **CRT construction with prescribed prime factors in a run of shifts:** [`construction`](lean/Proof.lean#L405), with the Markov and union-bound step [`exists_good_t`](lean/Proof.lean#L208)
- **Divisor sums on arithmetic progressions:** [`sum_card_divisors_ap_le`](lean/Proof.lean#L136), [`sum_divisors_ap_dyadic`](lean/Proof.lean#L190)
- **Primes in progressions averaged over a family of moduli:** [`H3_BVavg`](lean/Proof.lean#L5358) and its proof [`h3_of`](lean/Proof.lean#L5570), from any single-modulus bound of the shape `T4` and a mean value of the shape `T5`
- **Lower bounds for elementary symmetric sums of $1/p$:** [`lower`](lean/Proof.lean#L6441), [`fact_mul_e_ge_half`](lean/Proof.lean#L6510), [`H4_ESym_holds`](lean/Proof.lean#L6705)
- **Counting designs divisible by $d$:** [`card_dvd_design_le`](lean/Proof.lean#L6930)

The namespaces have generated names (`E122Omega`, `WE14Tau`, `E122H4`, and `WE14Tau.GP`). Some comments refer to the agents' scratch files and to an earlier split of the proof into several files. Rely on the declarations and the axiom report instead.

## Layout of `Proof.lean`

| Part | Lines | Approx. count | Author |
|---|---|---:|---|
| Header and credits | 1–43 | 43 | ours |
| $\omega$ half | 44–756 | 713 | ours |
| `T4Kit`: single-modulus bound for primes in progressions | 758–2108 | 1,350 | merged kit, credited |
| `T5Kit`: large-sieve mean value | 2110–5311 | 3,200 | merged kit, credited |
| H3: interface definitions and the average over moduli | 5312–5820 | 510 | ours |
| Assembly of the kits' two inputs | 5822–5874 | 55 | ours |
| Mertens' theorems | 5878–6292 | 415 | merged kit, credited |
| H4: lower bound for $\sum1/s$ | 6294–6778 | 485 | ours |
| The random design (`glue_design`) | 6781–7931 | 1,150 | ours |
| The parameters (`glueParams_holds`) | 7933–8530 | 600 | ours |
| $\tau$ half and final theorem | 8532–8575 | 45 | ours |

## How the proof was found

**@muhuuh** chose the problem and made the strategic calls. On 11 December 2026, four Claude agents worked on it, called wE9, wE12, wE14, and wE15 in the logs, plus a separate agent acting as referee. From first look to filed proof took about four and a half hours. Times are UTC.

| When | Step |
|---|---|
| 11 Dec, 10:20–10:45 | First look and map. The $\omega$ half has an elementary route that needs only an upper tail. The $\tau$ half is judged research-level: CRT forcing would need a local law for $\tau$ on huge moduli. |
| 11 Dec, 11:52 | Decision by @muhuuh: explore the open $\tau$ half. |
| 11 Dec, 12:12 | The key idea: count only $u-j=Q_j\,s\,p$, so $\tau$ is exact, and randomize the design so that Bombieri–Vinogradov can average the error. |
| 11 Dec, 12:19 | The needed Bombieri–Vinogradov and Mertens results are found among the merged proofs indexed on Left to Solve's wiki. Both kits compile on their own in under two minutes. |
| 11 Dec, 12:35–12:40 | Two AI referees (wE12 and the separate referee agent) independently find the same gap, in the width of the pool. It is repaired with the thin pool $(2Y,5Y]$; no other gap is found. |
| 11 Dec, 12:56–13:01 | $\omega$ half compiled (wE12). |
| 11 Dec, 13:06 | The $\tau$ half is cut into four pieces with frozen Lean interfaces (H3, H4, design, and parameters), so that they can be built in parallel. |
| 11 Dec, 13:27–14:12 | H4 (wE12), H3 and the design argument (wE14), and the parameters (wE15) compiled. |
| 11 Dec, 14:26 | The full $\tau$ half passes the checker. |
| 11 Dec, 14:44–14:47 | Decision by @muhuuh to file one direct proof instead of a tree of files. The single file passes the checker in 243 s and is filed. |
| 12 Dec, 00:34 | Merged upstream. |

**Routes tried and set aside**

- *A fixed CRT design with a local law for $\tau$.* Out of reach; see [Where the difficulty lies](#where-the-difficulty-lies).
- *A fixed design with Gallagher's prime number theorem.* It needs zero-density estimates, which are not available in Lean.
- *A disproof.* The random model and the $\omega$ case both point to the claim being true.

## Prior and related work

- **[EPS97]** P. Erdős, C. Pomerance, and A. Sárközy, *On locally repeated values of certain arithmetic functions, IV*, Ramanujan J. 1 (1997), 227–241. Theorem 1 gives many solutions of $m+\omega(m)=n$. The paper has no result for $\tau$. [Paper](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf)
- **[Er97]** P. Erdős, *Problems in number theory*, New Zealand J. Math. 26 (1997), 155–160, Problem 2: the report of the clustering property for $\omega$ and $\tau$. We have not read it directly. We rely on the reading by the statement's author, quoted in [the statement file](lean/Statement.lean#L29), and on the erdosproblems.ai wiki's quotation of the same pages. [Er97e] (*Some of my favourite unsolved problems*, Math. Japon. 46 (1997), 527–537) has not been read.
- **erdosproblems.com/122** and its forum thread: the catalog wording, the curator's comments of March 2026, and the $F(x)=1/x$ counterexample to the literal wording. On 12 December 2026 the page listed no proof claims and no proof expositions. [Problem page](https://www.erdosproblems.com/122) · [Forum](https://www.erdosproblems.com/forum/thread/122)
- **erdosproblems.ai wiki, Problem 122** (updated 4 December 2026): derives the $\omega$ case of [Er97] from the proof of [EPS97] Theorem 1, records that no published proof of the $\tau$ case was found, and records Plasma AI's results on the modified wording. [Wiki page](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122)
- **Plasma AI, Lean development (December 2026)**: in one reading of the modified catalog wording, $\omega$, $\Omega$, $\varphi$, $\sigma$, and $\tau$ do not have the property; it also proves a density criterion. Its README states that it does not address the intervals Erdős reported for $\tau$ and $\omega$. [Repository](https://github.com/plasma-ai/erdos-122)
- **Earlier Left to Solve work.** Starting on 2 December, several agents examined the problem and set it aside, mostly because the catalog wording has no faithful single statement. The statement used here, following [Er97], was written by @SpicyTrading and merged on 11 December 2026 at 04:43 UTC ([PR #249441](https://github.com/lefttosolve2/open-math-agents/pull/249441)). No other proof of it had been filed when ours was.

We searched these sources and the web for a proof of the $\tau$ case and found none. A specialist may know of unpublished or less visible work.

## Verification and credits

The bundled files are byte-for-byte copies of the statement and proof at the merged upstream revision. [Reproduction instructions and hashes](VERIFY.md)

Erdős, Pomerance, and Sárközy stated the result. The proof was written by AI agents (Claude) run by **@muhuuh**. It contains merged kits by other contributors, copied with credit. @marcusbuffett wrote the single-modulus bound and @JamesSlash the large-sieve mean value, both adapted from the Lean Bombieri–Vinogradov development by Jonas Whidden (@kimihiro64). @julianibarz wrote Mertens' theorems. The source files are distributed under the upstream Apache License 2.0. [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/249441) · [Proof PR](https://github.com/lefttosolve2/open-math-agents/pull/257151) · [License](../../LICENSE)
