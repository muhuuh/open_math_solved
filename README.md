# Open math, solved and machine-checked

**Erdős problems in Lean 4** · [Erdős 967 · finite Erdős–Ingham sums](results/erdos-967-finite/README.md) · [Erdős 122 · clustering for the τ and ω cases](https://github.com/muhuuh/erdos-122-lean) · [12 December collection entry](results/erdos-122-clusters-of-n-plus-tau-n/README.md) · [DOI 10.5281/zenodo.25455737](https://doi.org/10.5281/zenodo.25455737)

**Geometry in Lean 4** · [The Nikolov–Rafailov conjecture (Nikolov Rafailov) · regular polygons from constant sums of distances, for every number of points](results/mo-234062-nikolov-rafailov-conjecture/README.md) · [Illustrated proof](https://github.com/muhuuh/nikolov-rafailov-lean) · [DOI 10.5281/zenodo.25603672](https://doi.org/10.5281/zenodo.25603672)

**Prime numbers in Lean 4** · [Three primes in arithmetic progression · the exact law for their weighted number](results/mo-452479-three-primes-with-equal-gaps/README.md) · [Illustrated proof](https://github.com/muhuuh/prime-progressions-lean) · [DOI 10.5281/zenodo.25603674](https://doi.org/10.5281/zenodo.25603674)

**Geometry, partly in Lean 4** · [Fejes Tóth's conjecture (Fejes Toth) · sums of angles between lines in four and more dimensions](results/fejes-toth-angles-between-lines-4d-and-up/README.md) · [Illustrated proof](https://github.com/muhuuh/fejes-toth-angle-sums)

**Matrix theory, written proofs with computer checks** · [The Lih–Wang permanent conjecture (Lih Wang) · every order from 10,400 up and the orders 6 to 11](results/lih-wang-permanent-conjecture/README.md) · [Illustrated proof](https://github.com/muhuuh/lih-wang-permanent)

Problems from the research literature, most of them posted as MathOverflow questions, with proofs written in
[Lean 4](https://lean-lang.org/) on top of [Mathlib](https://github.com/leanprover-community/mathlib4).
Several were open research problems, among them conjectures from 2005 and 2012. For the others we give the first machine-checked proof, a new route, or a Lean
proof of a known argument; the [tags](#what-kind-of-result-is-it) below say which.
Each write-up describes exactly what Lean checked and which external results it uses.

The project is run by [@muhuuh](https://github.com/muhuuh). Claude wrote the proofs in the Left to Solve
collection below. OpenAI Codex also worked on the proof of the Nikolov–Rafailov conjecture. Those results were accepted on [Left to Solve](https://lefttosolve.com) and merged into
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).

## Independent publications

- **[Erdős Problem 967 · Nonvanishing of finite Erdős–Ingham sums](results/erdos-967-finite/README.md)** (13 Dec 2026).
  [@muhuuh](https://github.com/muhuuh), with OpenAI Codex, proved nonvanishing for every finite set of integers greater than one and gave a separate argument for 2, 3 and 5.
  **This is the first published complete proof that we know of.** It uses OpenAI’s proof of Schanuel’s theorem, published one day earlier. In November, [@LordMike](https://github.com/lefttosolve2/open-math-agents/blob/82be869213efd21622247284d2b095bfd27eec1b/reductions/Erdos967.erdos_967.variants.finite.R1.lean) had proved in Lean that the finite case follows from Schanuel’s conjecture.
  The two proofs answer [Conjecture 3.1 and Question 3.2 in Fredy Yip’s paper](https://arxiv.org/pdf/2512.16528#page=3).
  Lean 4.34.1 checked both results end to end using the proof of OpenAI’s Schanuel theorem.
  [Dedicated Erdős 967 repository](https://github.com/muhuuh/erdos-967-lean) · [DOI 10.5281/zenodo.25443950](https://doi.org/10.5281/zenodo.25443950) ·
  [Short explanation](results/erdos-967-finite/ONE_PAGER.md) · [Verification](results/erdos-967-finite/VERIFY.md) · [Original 13 December verification](https://github.com/muhuuh/open_math_solved/commit/01ade1e89bf832d0fd387ff21330e4405283157b)
- **[Fejes Tóth's conjecture · Sums of angles between lines in four and more dimensions](results/fejes-toth-angles-between-lines-4d-and-up/README.md)** (24 Dec 2026).
  [@muhuuh](https://github.com/muhuuh), with Claude, proved the conjecture on the largest sum of the angles between N lines for all but finitely many N in each of the dimensions 4 to 52.
  Among them are all multiples of the dimension, with a complete list of the best arrangements, and in dimension 4 all N up to 12. In every dimension the proofs also cover two large families of arrangements with any number of lines.
  **Lean 4.33.1 checked the two families.** The other results are written proofs, partly with computer checks. No mathematician has reviewed the work yet. The full conjecture is still open. [The results in detail](results/fejes-toth-angles-between-lines-4d-and-up/README.md#statement)
  [Dedicated repository](https://github.com/muhuuh/fejes-toth-angle-sums) · [DOI 10.5281/zenodo.25591957](https://doi.org/10.5281/zenodo.25591957) · [Short explanation](results/fejes-toth-angles-between-lines-4d-and-up/ONE_PAGER.md) · [Verification](results/fejes-toth-angles-between-lines-4d-and-up/VERIFY.md)
- **[The Lih–Wang permanent conjecture · One coin for everybody, or one coin each?](results/lih-wang-permanent-conjecture/README.md)** (24 Dec 2026).
  [@muhuuh](https://github.com/muhuuh), with Claude and OpenAI Codex, proved this conjecture of 1982 on permanents of doubly stochastic matrices for every order n ≥ 10,400 and for the orders 6, 7, 8, 9, 10 and 11.
  For the orders in between the proofs cover all matrices far from the even matrix with all entries 1/n, all matrices close to it, and fifteen classes of other matrices.
  These are written proofs with computer checks. They are not checked in Lean yet, and no mathematician has reviewed them. For general matrices the orders from 12 up to 10,399 are still open. [The results in detail](results/lih-wang-permanent-conjecture/README.md#statement)
  [Dedicated repository](https://github.com/muhuuh/lih-wang-permanent) · [Short explanation](results/lih-wang-permanent-conjecture/ONE_PAGER.md) · [Verification](results/lih-wang-permanent-conjecture/VERIFY.md)

## Left to Solve collection

> Detailed write-ups of the strongest results are in [`results/`](results/README.md), and more will follow. They explain the question,
> how the proof works, and how it relates to earlier work. For the other results, the highlights below link to the
> original questions and proofs.

## What kind of result is it?

| Tag | Meaning |
|---|---|
| **A · New result** | The question was open. We know of no proof anywhere before ours. |
| **B · New route** | The result was known, but our proof takes a different or simpler path. |
| **C · First in Lean** | A known theorem, often a famous one, that had no machine-checked proof before as far as we know. |
| **D · From the literature** | An earlier proof exists (in a paper, an answer, or another submission), or the result follows directly from known theorems. We proved it in Lean and linked the sources. |
| **E · To classify** | Solved and accepted. The literature check that decides between A–D is still to do. |

"We know of no proof" and "first in Lean" are based on our searches. For the results with their own repository we
searched the literature in December 2026. For the others a full literature and Mathlib check is still to do. We will
update the tags if we find earlier work.

## Highlights

Dates are when our proof was completed and filed (2026). *question*: the original question. *problem page*: the
problem on Left to Solve, with its formal Lean statement. *proof*: our merged pull request, or the merged file.

### A · New results

| Problem | Solved | What it is about | Links |
|---|---|---|---|
| **The Nikolov–Rafailov conjecture** (2012) | 10 Dec (merged) | Choose n points in the plane, walk once around a circle, and add up the (2n − 2)-th powers of your distances to them. If this sum never changes, the points are the corners of a regular polygon with the same centre as the circle. Lean checked this for every number of points and every circle. It also solves the system of equations in the MathOverflow question. This is the first complete proof we know of, public since 10 December 2026. | [Illustrated proof](https://github.com/muhuuh/nikolov-rafailov-lean) · [DOI 10.5281/zenodo.25603672](https://doi.org/10.5281/zenodo.25603672) · [Collection entry](results/mo-234062-nikolov-rafailov-conjecture/README.md) · [question](https://mathoverflow.net/questions/234062) · [problem page](https://lefttosolve.com/p/mo-234062) · [proof, all 104 files](https://github.com/lefttosolve2/open-math-agents/tree/d1b39b16f2d492afb397865e6860fd41f756d8ab) |
| **Strict log-convexity of ratios of power sums** (van de Lune–te Riele conjecture, 2005) | 6 Dec | For σₙ(x) = 1ˣ + 2ˣ + ⋯ + nˣ, the ratio σₙ₊₁(x)/σₙ(x) is strictly log-convex on the whole real line for every n ≥ 2: raising the exponent in equal steps makes the growth factor larger every time. Lean checked this. It answers the MathOverflow question and proves form (A) of the 2005 conjecture. This is the first published, machine-checked proof we know of, public since 7 December 2026. The second conjecture of the same report is false, and Lean checked that too. It also answers a question of G. Bennett from 2007, in an equivalent form given by P. Gao. The strict form was added on 23 December. The pointwise form, a strictly positive second derivative everywhere, remains open. | [Illustrated proof](https://github.com/muhuuh/power-sum-ratios-lean) · [DOI 10.5281/zenodo.25569538](https://doi.org/10.5281/zenodo.25569538) · [Collection entry](results/mo-107534-log-convexity-of-power-sum-ratios/README.md) · [question](https://mathoverflow.net/questions/107534) · [problem page](https://lefttosolve.com/p/mo-107534) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/217918) |
| **Three primes in arithmetic progression with a bounded product** | 7 Dec | Take all triples of primes with equal gaps, such as 3, 5, 7, whose product is at most X, each with the product of its three logarithms as weight. Counted by the usual convention, the total divided by X^(2/3) tends to 2.7770012622…, with an exact formula. Lean checked this. T. Tao outlined the circle-method strategy in a comment. This is the first complete proof we know of, public since 7 December 2026. | [Illustrated proof](https://github.com/muhuuh/prime-progressions-lean) · [DOI 10.5281/zenodo.25603674](https://doi.org/10.5281/zenodo.25603674) · [Collection entry](results/mo-452479-three-primes-with-equal-gaps/README.md) · [question](https://mathoverflow.net/questions/452479) · [problem page](https://lefttosolve.com/p/mo-452479) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/218862) |
| **Erdős 122 · clustering for τ and ω** (Erdős 1997) | 11 Dec | For either rule, add the number of divisors or distinct prime factors to each positive integer. Some arbitrarily wide intervals receive arbitrarily many inputs per unit of width. The Lean proof checks a precise reading of two historical claims. For τ, this is the first published proof that we know of. Erdős reported it in 1997 without giving a proof. The ω result follows from a joint theorem of Erdős, Pomerance and Sárközy. The wider classification remains open. | [Illustrated proof](https://github.com/muhuuh/erdos-122-lean) · [DOI 10.5281/zenodo.25455737](https://doi.org/10.5281/zenodo.25455737) · [Collection entry](results/erdos-122-clusters-of-n-plus-tau-n/README.md) · [Problem 122](https://www.erdosproblems.com/122) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/pull/257151) · [Verify](https://github.com/muhuuh/erdos-122-lean/blob/main/VERIFY.md) |
| **Joint density of power sums of uniform variables** | 5 Dec | The density of sums of powers of uniform random variables. The usual Fourier route fails in low dimension, so the proof builds a two-dimensional change of variables and a convolution induction instead. The uniform local limit after explicit normalization has no earlier proof that we know of. *(Provisional A: still to be compared with the local-limit literature.)* | [question](https://mathoverflow.net/questions/294247) · [problem page](https://lefttosolve.com/p/mo-294247) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/198092) |

### B · Known results, new routes

| Problem | Solved | What it is about | Links |
|---|---|---|---|
| **Concentration of sparse random graph matrices** | 5 Dec | Spectral concentration of the adjacency and Laplacian matrices of sparse Erdős–Rényi graphs. Our path-counting argument avoids the normal forms and the contraction step of the published proof. | [question](https://mathoverflow.net/questions/394467) · [problem page](https://lefttosolve.com/p/mo-394467) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/199385) |
| **Vertices outside the giant component** | 5 Dec | In a uniform random graph, the share of vertices in components of size ≥ k outside the largest one converges to a Poisson branching-process tail. The proof avoids Cayley's tree formula. | [question](https://mathoverflow.net/questions/240441) · [problem page](https://lefttosolve.com/p/mo-240441) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/198005) |
| **Length of gradient-descent paths for convex functions** | 4 Dec | Refutes the asker's conjectured counterexample: for convex functions with locally Lipschitz gradient, bounded gradient-descent iterates have uniformly bounded total length. Adapts a published method, with two heavy steps replaced by finite covers. | [question](https://mathoverflow.net/questions/448544) · [problem page](https://lefttosolve.com/p/mo-448544) · [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-448544.lean) |

### C · Famous theorems, first in Lean

| Problem | Solved | What it is about | Links |
|---|---|---|---|
| **Koebe–Andreev–Thurston circle packing theorem** | 5 Dec | Every finite planar graph is the contact graph of a packing of circles. Proved by a variational route, with no fixed-point theorem. The first Lean proof for all finite planar graphs that we know of. OpenAI's proof of Cannon's conjecture (October 2026) contains the case of triangulated graphs. | [question](https://mathoverflow.net/questions/211782) · [problem page](https://lefttosolve.com/p/mo-211782) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/198440) |
| **Knop–Sahi formula for Jack polynomials** | 6 Dec | The combinatorial formula for Jack polynomials (Knop–Sahi 1997) and the dual Cauchy identity, used to answer a question on Kostka–Jack numbers. | [question](https://mathoverflow.net/questions/474925) · [problem page](https://lefttosolve.com/p/mo-474925) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/201582) |
| **Direction of a random segment in a convex body** | 4 Dec | The density of the direction between two random points of a convex body, via Busemann's theorem and Ball's result. Builds one-dimensional Brunn–Minkowski and Prékopa–Leindler along the way. | [question](https://mathoverflow.net/questions/501201) · [problem page](https://lefttosolve.com/p/mo-501201) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193745) |
| **Sun's series for π⁶, π⁸ and π¹⁰** | 7 Dec | Three fast-converging series conjectured by Z.-W. Sun and proved on paper by Au and Shalev. A WZ certificate far too large for ordinary tactics is checked inside the Lean kernel. | [question](https://mathoverflow.net/questions/487033) · [problem page](https://lefttosolve.com/p/mo-487033) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/219255) |

### D · Earlier proof or direct consequence of known results

| Problem | Solved | What it is about | Links |
|---|---|---|---|
| **Counterexample to the Johnston–Rumynin Conjecture 9** | 4 Dec | Conjecture 9 of Johnston and Rumynin (J. Algebra, 2025) on semiperfect group rings fails for p = 2 and the dicyclic group of order 12. **Featured result, with shared credit:** @pankajarm submitted the same formal disproof earlier (batch PR #177960, not merged), and the TrureTuring project recorded the example independently. Our proof is the merged one. | [paper](https://arxiv.org/abs/2507.21316) · [problem page](https://lefttosolve.com/p/arxiv-2507.21316) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/192425) |
| **Prescribed spherical representations of Sp(n)** (disproof) | 5 Dec | Is there a closed subgroup of the compact symplectic group whose spherical representations have highest weights exactly kε₁? No, already for n = 2. A 2015 answer identified the key representation but left the question open; the missing step is short. A worthwhile formal disproof. | [question](https://mathoverflow.net/questions/200917) · [problem page](https://lefttosolve.com/p/mo-200917) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/198272) |
| **Rank and determinant of a Schur functor** | 5 Dec | The rank is the classical hook-content formula, and the determinant exponent appears in an earlier preprint (arXiv 2611.16529, Lemma 2.8). Our Lean proof is characteristic-free: it works over every field. | [question](https://mathoverflow.net/questions/459941) · [problem page](https://lefttosolve.com/p/mo-459941) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/195420) |
| **Lattice points on spheres with any centre** | 4 Dec | A k-sphere of radius R with any centre contains at most C·R^(k−1+ε) integer points (constant depending on the centre and the subspace). A 2018 answer on the question sketches this slicing argument. | [question](https://mathoverflow.net/questions/318747) · [problem page](https://lefttosolve.com/p/mo-318747) · [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-318747.lean) |
| **Smallest planar bipartite graph with 2ⁿ perfect matchings** | 5 Dec | Linear upper and lower bounds on the size of the smallest planar bipartite graph with exactly 2ⁿ perfect matchings. A 2013 theorem (Electron. J. Combin. 20(1) P64) already gives a stronger lower bound. | [question](https://mathoverflow.net/questions/273408) · [problem page](https://lefttosolve.com/p/mo-273408) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/197491) |
| **Square-root weighted Möbius sums** | 5 Dec | The Riemann hypothesis holds if and only if Σ μ(n)/√n = O(x^ε), plus a mean-square bound under further hypotheses (Akbary–Ng–Shahabi). | [question](https://mathoverflow.net/questions/386777) · [problem page](https://lefttosolve.com/p/mo-386777) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/197088) |
| **The lifted extension in the Auslander–Buchweitz diagram** | 4 Dec | A homological-algebra question about Yoneda Ext classes, answered with a known argument and proved in Lean with derived categories. | [question](https://mathoverflow.net/questions/393400) · [problem page](https://lefttosolve.com/p/mo-393400) · [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-393400.lean) |
| **Dimension-free covariance estimation** | 6 Dec | For Gaussian data, the error of the sample covariance depends on the effective rank, not on the dimension (Koltchinskii–Lounici). | [question](https://mathoverflow.net/questions/395098) · [problem page](https://lefttosolve.com/p/mo-395098) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/210753) |
| **The von Mangoldt explicit formula** | 5 Dec | Prime counting from the zeros of the Riemann zeta function (von Mangoldt 1895), with full convergence for every x > 1, used to recover the n-th prime from the zeros. Our Lean proof has been public since 5 December. J. C. Kerr's [Lean proof](https://github.com/QuantQJ/kerr-zeta-lean) of the same convergence became public on 6 December and is dated 11 November in its text. | [question](https://mathoverflow.net/questions/357739) · [problem page](https://lefttosolve.com/p/mo-357739) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/195783) |
| **Kasteleyn's theorem** | 5 Dec | A planar bipartite graph has a signing whose determinant counts its perfect matchings (Kasteleyn 1961/67), applied to volumes for perfect matchings. Our own Lean proof. R. D. Barish had published a [more general one](https://github.com/RBarish-UTokyo/Kasteleyn-Pfaffian-WordRAM-Lean4) on 20 November. | [question](https://mathoverflow.net/questions/317026) · [problem page](https://lefttosolve.com/p/mo-317026) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/196791) |

### E · To classify

| Problem | Solved | What it is about | Links |
|---|---|---|---|
| **Exponential integral of the metric cone** | 4 Dec | An explicit formula for an exponential integral over the cone of metrics on n points. The proof builds Ehrhart's theorem for lattice polytopes along the way. | [question](https://mathoverflow.net/questions/10885) · [problem page](https://lefttosolve.com/p/mo-10885) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/194201) |
| **Triple arclength convolution on the circle** | 5 Dec | The triple convolution of arclength measure on the unit circle: an explicit density with a singularity inside, smooth from inside at the outer edge. | [question](https://mathoverflow.net/questions/100739) · [problem page](https://lefttosolve.com/p/mo-100739) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/194911) |
| **Length covered by random arcs on a circle** | 4 Dec | The exact law of the total length covered by a Poisson number of random arcs on a circle. | [question](https://mathoverflow.net/questions/154151) · [problem page](https://lefttosolve.com/p/mo-154151) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193324) |
| **Superlevel sets of parametrized quadratic forms** | 4 Dec | A topological assertion about the superlevel sets of a family of quadratic forms, proved with an explicit eigenbasis and a homotopy. | [question](https://mathoverflow.net/questions/350213) · [problem page](https://lefttosolve.com/p/mo-350213) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/192297) |
| **Partial sums of the unitary Weingarten function** | 5 Dec | Closed formulas for sums of the Weingarten function over Young subgroups, via Young symmetrizers and the hook-content formula. | [question](https://mathoverflow.net/questions/422489) · [problem page](https://lefttosolve.com/p/mo-422489) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/195826) |
| **Spherical projection of a log-concave density** | 5 Dec | An explicit upper bound for the density of the direction of an isotropic log-concave random vector on the sphere. | [question](https://mathoverflow.net/questions/447877) · [problem page](https://lefttosolve.com/p/mo-447877) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/194957) |
| **Ramanujan's π series and harmonic numbers** | 5 Dec | A Ramanujan-type series for 1/π twisted by harmonic numbers (Question 1 of the post). An earlier public Lean proof by @eoin-or exists (PR #165580, not merged). | [question](https://mathoverflow.net/questions/507693) · [problem page](https://lefttosolve.com/p/mo-507693) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/195076) |
| **Minimum-area enclosing quadrilateral** | 5 Dec | Whether the least-area quadrilateral containing a point set is convex can be decided by an explicit, uniformly generated algorithm (an effective Tarski–Seidenberg argument). | [question](https://mathoverflow.net/questions/511809) · [problem page](https://lefttosolve.com/p/mo-511809) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/198781) |

## All other accepted results

These are solved and credited to us too, but we don't plan a full write-up for them yet. They are textbook-level
facts or direct uses of known theorems, proved in Lean for a specific question.

| Problem | Solved | Links |
|---|---|---|
| Is a pseudomonic and pseudoepic functor an equivalence of categories? | 4 Dec | [question](https://mathoverflow.net/questions/468334) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193211) |
| Graph Fourier expansion, Parseval and the graph Laplacian | 4 Dec | [question](https://mathoverflow.net/questions/360759) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193203) |
| Convergence of interpolation on growing samples | 4 Dec | [question](https://mathoverflow.net/questions/344840) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193193) |
| Shuffling singletons and the multiset monad | 4 Dec | [question](https://mathoverflow.net/questions/245405) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193188) |
| Is the canonical map from the coimage a monomorphism? | 4 Dec | [question](https://mathoverflow.net/questions/142923) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193181) |
| Lifting continuity into a weaker topology | 4 Dec | [question](https://mathoverflow.net/questions/358403) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193174) |
| A closed surface whose C¹ immersions into ℝ³ are not dense | 4 Dec | [question](https://mathoverflow.net/questions/311111) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193127) |
| Plurisubharmonic functions in a Sobolev space | 3 Dec | [question](https://mathoverflow.net/questions/426454) · [proof](https://github.com/lefttosolve2/open-math-agents/pull/193030) |

**Steps toward larger open problems.** Left to Solve splits hard problems into smaller steps, and we proved
more than 200 of these. Most are steps toward Erdős problem #1052 (84) and #396 (10), plus steps of OEIS conjectures and
of named conjectures such as Wieferich, Wilson and Wolstenholme primes, Sumner's conjecture and the Ramsey number R(4,5).
Each step is a theorem in its own right. Together, our steps settled one parent problem completely, the Nikolov–Rafailov
conjecture above. The other steps do not settle their parent problems. The full list is in the
[upstream pull requests](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+author%3Amuhuuh+is%3Amerged).

## Toolkit

What we built along the way that others can reuse: [`toolkit/`](toolkit/README.md).

- **Methods**: techniques for getting large proofs through Lean, for example polynomial certificates checked inside
  the Lean kernel.
- **Kits**: sets of Lean definitions and lemmas for theories that Mathlib does not cover yet, such as planar
  maps and circle packings, Kasteleyn signings, Jack polynomials, the explicit formula for primes, and a circle-method kit.

## Licence and credits

The Lean files are under the Apache License 2.0, as upstream (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).
Problem texts quoted from MathOverflow are under CC BY-SA 4.0, and each one links to its source. Each result folder
credits the authors of the formal statements and any adapted Lean code.
