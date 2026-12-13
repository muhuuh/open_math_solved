# Finite sums in Erdős problem 967

**13 December 2026 · [Short explanation](ONE_PAGER.md) · [Lean sources and verification](VERIFY.md)**

Let $A$ be any finite set of integers greater than one. Using [OpenAI's Schanuel theorem][sc] we obtain

$$
1+\sum_{n\in A} n^{-1-it}\ne 0 \qquad(t\in\mathbb R).
$$

The main algebraic step is to eliminate one prime using a resultant. Reducing the resultant modulo that very prime proves it is nonzero. This works even for sets with many multiplicative relations, such as $\{2,4,8,12,18\}$.

**Verification status.** Lean 4.34.1 checked both theorems end to end. We used [Andrew Sutherland’s MIT export](https://math.mit.edu/~drew/schanuel/) of OpenAI’s proof of Schanuel’s theorem. The [check record](replay/checked.txt) lists the standard axioms used by both results. The [instructions](VERIFY.md) explain how to reproduce the checks. We publish these results independently of Left to Solve and make no priority claim.

Lean checked the proof of Schanuel’s theorem and applied it in each case. Neither final theorem assumes Schanuel’s theorem as a hypothesis. Both use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Case | End-to-end check on Lean 4.34.1 | Use of Schanuel’s theorem | Deduction alone on Lean 4.33.1 |
|---|---|---|---|
| All finite sets | [Verified · `finite`](replay/FiniteReplay.lean) | Dimension twice the number of distinct prime factors of the lcm | [42 seconds](lean/Proof.lean#L617) |
| The set $\{2,3,5\}$ | [Verified · `two_three_five`](replay/ThreeReplay.lean) | Dimension six | [36 seconds](lean/ThreePrimes967.lean#L433) |

The [two formal statements](lean/Statement.lean) record the exact quantifiers. [Verification notes](VERIFY.md) give the file hashes, axiom reports and commands.

## Which question?

The [original problem][problem] also allowed infinite increasing sequences with summable reciprocals. [Yip][yip] gave an infinite counterexample. Here we consider only the two finite statements in [Formal Conjectures][fc]. In particular the theorem applies to $A=\{2,3,5\}$, where $1/2+1/3+1/5=31/30$ and the triangle inequality alone does not settle the question.

## 1. Leave one prime out

The empty set is immediate, and at $t=0$ every summand is positive. Assume $A$ is nonempty and $t\ne0$. Let $B=A\cup\{1\}$, let $M$ be the least common multiple of $B$, and let $P$ be the set of its $k$ distinct prime divisors. For $q\in P$ write

$$
L_q=\log q,\qquad c=-1-it,\qquad x_q=\exp(cL_q).
$$

Unique factorization shows that the $L_q$ are linearly independent over $\mathbb Q$. In a rational linear relation among the $2k$ numbers $L_q,cL_q$, imaginary parts first kill the coefficients of the $cL_q$. The real parts then kill the remaining coefficients.

Apply [Schanuel's theorem][sc] to these $2k$ inputs. Together with their exponentials they generate a field of transcendence degree at least $2k$ over $\mathbb Q$. Since $\exp L_q=q$, this field lies in

$$
\mathbb Q\big(c,(L_q)_{q\in P},(x_q)_{q\in P}\big).
$$

Adjoining $c$ and the $k$ logarithms increases transcendence degree by at most $k+1$. Thus the $x_q$ have transcendence degree at least $k-1$. We can choose $p\in P$ such that the $x_q$ with $q\ne p$ are algebraically independent. The [Lean proof](lean/Proof.lean#L223-L257) takes a maximal independent subset and bounds its cardinality from below.

## 2. A zero gives two polynomial equations

Write $v(n)=(v_q(n))_{q\in P}$ for the prime exponents of $n$, put $D=v(M)$, and use $X^u=\prod_{q\in P} X_q^{u_q}$. Define

$$
F=\sum_{n\in B}X^{v(n)},\qquad
G=\sum_{n\in B}(M/n)^2X^{D-v(n)}.
$$

All exponents and coefficients are nonnegative integers. Since $\overline{x_q}=q^{-2}x_q^{-1}$,

$$
F(x)=\sum_{n\in B}n^{-1-it},\qquad
G(x)=M^2 x^D\overline{F(x)}.
$$

A zero of the sum would therefore be a common zero of $F$ and $G$. The next step ensures that the second equation imposes a genuine additional constraint.

## 3. A resultant that survives reduction modulo $p$

Use $X_p$ as the polynomial variable and $R=\mathbb Z[X_q:q\in P,\ q\ne p]$ as coefficient ring. Set $d=v_p(M)>0$. Both polynomials have degree $d$ in $X_p$. For $F$ this follows from the definition of the least common multiple. For $G$ use the term from $n=1$.

Let $H\in R$ be the resultant with degree bounds $(d,d)$. If $F(x)=G(x)=0$, the [Bézout identity for the resultant](lean/Proof.lean#L277-L285) gives $H((x_q)_{q\ne p})=0$.

Reduce coefficients modulo $p$. In $G$ precisely the terms with $v_p(n)=d$ survive, and these all have exponent zero in $X_p$. The reduction of $G$ is therefore a constant $b$ with respect to $X_p$. Its terms have distinct monomials in the remaining variables and nonzero coefficients, so $b\ne0$. The coefficient $a$ of $X_p^d$ in the reduction of $F$ is nonzero for the same reason.

Keep the original degree bounds when reducing the Sylvester determinant. Its triangular blocks give

$$
H\bmod p=a^d b^d\ne0.
$$

This is where using the [fixed-degree resultant](lean/Proof.lean#L271-L297) matters. The degree of $G$ has just dropped to zero. Consequently $H$ is a nonzero polynomial over $\mathbb Z$. Algebraic independence of the remaining $x_q$ rules out its vanishing there. This contradiction proves the assertion. When $k=1$ the resultant is simply a nonzero integer.

The [arithmetic specialization](lean/Proof.lean#L562-L615) verifies which coefficients survive and why they cannot cancel. The [final theorem](lean/Proof.lean#L617) includes the empty set and $t=0$.

## 4. A separate proof for 2, 3 and 5

Only the six-input instance of [Schanuel's theorem][sc] is needed here. Choose a pair of algebraically independent summands $x=q^{-1-it}$ and $y=r^{-1-it}$ by Section 1. Call the remaining summand $z=p^{-1-it}$.

If $1+x+y+z=0$, then $p^2(1+x+y)(1+\bar x+\bar y)=1$. Multiply by $q^2r^2xy$ and use $q^2x\bar x=r^2y\bar y=1$. The pair $(x,y)$ annihilates

$$
p^2(1+X+Y)(q^2r^2XY+r^2Y+q^2X)-q^2r^2XY.
$$

This rational polynomial has total degree at most three. Its value at $(1,0)$ is $p^2q^2\ne0$, contradicting independence. See the [polynomial argument](lean/ThreePrimes967.lean#L33-L58) and [choice of pair](lean/ThreePrimes967.lean#L433-L456).

In fact it suffices to find one pair with no nonzero polynomial relation of total degree at most three. This weaker sufficient condition is the subject of [our separate reduction on Left to Solve][split]. A proof of the reduction alone leaves that condition to prove.

## How the proof took shape

On 12 December we first treated the three-prime case by eliminating one summand. In the general case we considered extending a $p$-adic norm to control the omitted prime. The resultant lets us perform the decisive calculation in a polynomial ring over a finite field, without constructing a valuation on a field of complex numbers. Both Lean deductions passed that day with the transcendence bound supplied as an argument.

The [resultant lemmas](lean/Proof.lean#L271-L297) can be used separately. They apply whenever a change of coefficients preserves the chosen leading coefficient of one polynomial and sends the other polynomial to a nonzero constant.

## Provenance and credits

- In a [July 2026 discussion][forum], AMeiburg reported a Schanuel and conjugation argument attributed to Claude Opus. Earlier Left to Solve reductions include LordMike's [finite R1][fr1] and [three-prime R1][tr1], FaizalAzman's [finite R2][fr2], and Zauberio's [finite R3][fr3]. The argument here certifies the elimination by reducing a resultant modulo a selected prime.
- The transcendence input is [OpenAI, *Schanuel's conjecture*][paper]. The [Lean statement][sc] calls [the proof module][proof] at revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. We rely on that result as a published theorem.
- The Lean files retain source links for the helper lemmas adapted from the [Left to Solve wiki](https://wiki.lefttosolve.com). See [NOTICE](NOTICE) for attribution and licensing. The deductions and this note were prepared with OpenAI Codex for [@muhuuh](https://github.com/muhuuh).

[problem]: https://www.erdosproblems.com/967
[fc]: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/967.lean#L71-L86
[yip]: https://arxiv.org/abs/2512.16528
[forum]: https://www.erdosproblems.com/forum/thread/967#post-7834
[split]: https://github.com/lefttosolve2/open-math-agents/pull/280660
[fr1]: https://github.com/lefttosolve2/open-math-agents/blob/82be869213efd21622247284d2b095bfd27eec1b/reductions/Erdos967.erdos_967.variants.finite.R1.lean
[fr2]: https://github.com/lefttosolve2/open-math-agents/blob/82be869213efd21622247284d2b095bfd27eec1b/reductions/Erdos967.erdos_967.variants.finite.R2.lean
[fr3]: https://github.com/lefttosolve2/open-math-agents/blob/82be869213efd21622247284d2b095bfd27eec1b/reductions/Erdos967.erdos_967.variants.finite.R3.lean
[tr1]: https://github.com/lefttosolve2/open-math-agents/blob/82be869213efd21622247284d2b095bfd27eec1b/reductions/Erdos967.erdos_967.variants.two_three_five.R1.lean
[paper]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf
[sc]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15
[proof]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L736-L740
