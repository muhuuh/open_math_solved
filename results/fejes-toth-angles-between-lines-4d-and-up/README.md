# Sums of angles between lines · New cases of Fejes Tóth's conjecture in four and more dimensions

[Dedicated edition with animation](https://github.com/muhuuh/fejes-toth-angle-sums) · [Full mathematical proof](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md) · [Lean verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md)

Take $N$ lines through one point of $\mathbb R^d$, repetitions allowed. How large can the sum of all pairwise angles be? In 1959 L. Fejes Tóth conjectured for ordinary space that nothing beats three mutually orthogonal lines with the $N$ lines divided over them as evenly as possible. The same question makes sense in every dimension. We prove the conjectured answer for many numbers of lines in four and more dimensions, and in every dimension for two large families of arrangements. **Lean checked the two families. The other results are written proofs, partly with computer checks. The conjecture itself stays open.**

[One-pager for a general audience](ONE_PAGER.md) · [Reproduce the Lean check](VERIFY.md) · [Original paper of 1959](https://doi.org/10.1007/BF02063286)

[![Six lines through one point of ordinary space turn from an even spread into three piles at right angles. The sum of the 15 angles between them grows from 952 to 1080 degrees.](figures/six-lines.gif)](ONE_PAGER.md)

## Facts

| | |
|---|---|
| Kind of publication | Independent publication by [@muhuuh](https://github.com/muhuuh), written by Claude agents. It is not part of the Left to Solve collection. |
| Dates | Results 1, 2 and 3 were proved on 22 December 2026, results 4 and 5 on 24 December 2026. We found these proofs independently. The dates come from our own work log. |
| Size of the Lean part | [`Final.lean`](lean/Final.lean), 2,244 lines (result 5), and [`Theorem4.lean`](lean/Theorem4.lean), 2,082 lines (result 4). Each needs only Mathlib. |
| Build | 79 s and 104 s on a laptop with a prebuilt Mathlib (Lean 4.33.1) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Review | All authors and all readers so far are AI agents in one project. No mathematician has reviewed the work yet. |

**What is checked where**

| Status | Claims |
|---|---|
| Checked by Lean | Results 4 and 5, in every dimension. Also that the bound is attained. [All fifteen theorems](lean/README.md#what-is-proved) |
| Written proof with computer checks, not checked by Lean | Result 1 (interval arithmetic, two separate programs) and result 3 (two certificates in exact arithmetic) |
| Written proof, not checked by Lean | Result 2, which uses result 1, and the case of at most $2d$ lines |

## Statement

Write $N=dk+r$ with $0\le r<d$. Then $d$ piles that are as equal as possible contain $T_d(N)=d\ k(k-1)/2+rk$ pairs of equal lines. The conjecture says that the sum of all pairwise angles is at most

$$
90^\circ\cdot\Bigl(\frac{N(N-1)}2-T_d(N)\Bigr).
$$

| | Result | Found |
|---|---|---|
| **1** | For $4\le d\le52$ the conjecture holds for all $N$ divisible by $d$, also in the form for measures and with a complete list of all best arrangements | independently, 22 December 2026. **The complete list is new**, a part of it is also in Stone's work |
| **2** | For $4\le d\le52$ the conjecture holds for all $N\ge N_0(d)$. The proof gives no value for $N_0(d)$ | 22 December 2026, **new** |
| **3** | In $\mathbb R^4$ the conjecture holds for all $N\le12$. In every dimension it holds for all $N\le2d$ | independently, 22 December 2026. **$N=9,10,11$ are new** |
| **4** | In every dimension the bound holds for $d$ mutually orthogonal lines, each repeated at least $3.5(m-1)$ times, and $m$ further lines in any position | 24 December 2026, **new** for $d\ge4$ |
| **5** | In every dimension and for every $N$ the bound holds if all lines are spanned by vectors with nonnegative coordinates in one common orthonormal basis. It also holds for any lines inside mutually orthogonal planes and lines, together with any number of copies of one more line | 24 December 2026, **new** for $d\ge4$, except lines with at most two nonzero coordinates in one common basis |

"New" means that we found no earlier proof on 24 December 2026 in arXiv, Zenodo, GitHub and the web. Where the word is missing, we make no statement about priority. [Limits of that claim](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md#what-can-be-credited-to-this-work)

![A table of dimensions 2 to 12 and numbers of lines from 2 to 30 that shows where the conjecture is proved by others, proved here and partly also by others, proved here and new, or open.](figures/known-cases.png)

In Lean the lines are given by unit vectors, and `maxAngleSum d N` is the conjectured value. This is the second part of result 5. [Statement](lean/Statement.lean#L110) · [Checked theorem](lean/Final.lean#L2221)

```lean
def PlanesAndOneLine : Prop :=
  ∀ (d N : ℕ) (ι : Type) (E : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ s s', s ≠ s' → ∀ y ∈ E s, ∀ z ∈ E s', inner ℝ y z = 0) →
    (∀ s, Module.finrank ℝ (E s) ≤ 2) →
    (∀ i, ‖v i‖ = 1) →
    (∀ i, (∃ s, v i ∈ E s) ∨ SameLine (v i) t) →
    angleSum v ≤ maxAngleSum d N
```

## Proof at a glance

1. **Three lines at a time.** Result 1 is a three-point bound, carried by induction on the dimension. The last inequality involves only three lines, and four checks with interval arithmetic cover all 49 dimensions. [Part 1](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part1_measure.md)
2. **Very many lines.** Counterexamples with more and more lines would come close to one of the best distributions of result 1. A direct estimate and Turán's theorem exclude them. [Part 2](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part2_large_N.md)
3. **A smallest counterexample.** Result 3 extends the inequality of Chen, Hu and Xu by one more group of lines in $\mathbb R^4$. Two exact certificates close the last pattern, five lines with only acute angles. [Part 3](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part3_nine_to_eleven.md)
4. **Rounding to one basis.** Every line gets one of $d$ orthogonal axes as a label, some of them at random. At most $d$ classes force some number of pairs into a common class. [Part 4](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part4_near_best_sets.md) · [`Theorem4.lean`](lean/Theorem4.lean#L2065)
5. **Splitting lines.** One of the orthogonal components of a line can replace it without lowering the sum of the angles, if certain signs agree. [Section 4.8](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part4_near_best_sets.md#48-a-larger-family-splitting-the-lines) · [`Final.lean`](lean/Final.lean#L2177)

## Scope and open questions

- **Dimension 4:** 13, 14, 15, 17 lines and so on are open, up to $N_0(4)$, for which the text gives no value.
- **Dimensions 5 to 52:** open are the numbers above $2d$ and below $N_0(d)$ that are not multiples of $d$.
- **Dimensions from 53 on:** almost everything beyond $2d$ lines and results 4 and 5 is open.

## Prior work and credits

L. Fejes Tóth asked the question in [1959](https://doi.org/10.1007/BF02063286). The plane was settled by [F. Fodor, V. Vígh and T. Zarnócz](https://doi.org/10.1007/s00013-015-0847-1) and by [D. Bilyk and R. W. Matzke](https://arxiv.org/abs/1801.07837), three-dimensional space by [S. Chen, Y. Hu and Z.-F. Xu](https://github.com/ZhefengXu/On-the-Fejes-Toth-problem-in-dimension-three). Result 3 uses their method, and result 1 starts from their theorem. [B. Stone](https://github.com/blakestone-x/math) has the lines with at most two nonzero coordinates in one common basis, with all best arrangements among them. [All references](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md#references)

[@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents wrote the proofs, the programs, the Lean files and these pages. To cite this work, use the [citation file](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/CITATION.cff).
