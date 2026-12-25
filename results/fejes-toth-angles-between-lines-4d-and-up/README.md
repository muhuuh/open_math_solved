# Fejes Tóth's conjecture · Sums of angles between lines in four and more dimensions

[Dedicated edition with animation](https://github.com/muhuuh/fejes-toth-angle-sums) · [Full mathematical proof](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md) · [Lean verification](VERIFY.md) · [DOI 10.5281/zenodo.25591957](https://doi.org/10.5281/zenodo.25591957) · [History and credit](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md)

Take $N$ lines through one point of $\mathbb R^d$, repetitions allowed. Any two of them enclose an angle between $0^\circ$ and $90^\circ$. **How large can the sum of all these angles be?**

Six lines that are spread out evenly in ordinary space reach $952^\circ$. Three piles of two at right angles reach $1080^\circ$. In 1959 L. Fejes Tóth conjectured for ordinary space that nothing beats three mutually orthogonal lines with the $N$ lines divided over them as evenly as possible. In $\mathbb R^d$ the same question asks for $d$ mutually orthogonal lines. Others have settled $d=2$ and $d=3$.

**In each of the dimensions 4 to 52, we prove the conjecture for all but finitely many $N$. In every dimension, we prove it for two large families of arrangements with any number of lines, and Lean has checked this part.**

**New in this work** ([what "new" means](#statement))

- **All very large numbers of lines** in each of the dimensions 4 to 52. Only finitely many numbers are left open there.
- **All multiples of the dimension** in dimensions 4 to 52, with the **complete list of all best arrangements**.
- **Every number of lines up to 12** in dimension 4, and up to $2d$ in every dimension $d$ from 4 on.
- **Two large families of arrangements** with any number of lines, in every dimension from 4 on, checked by Lean. Only a [special case](#prior-work-and-credits) of them was published before.

We found all of these results ourselves and independently, the first three on 22 December 2026 and the two families on 24 December 2026.

[One-pager for a general audience](ONE_PAGER.md) · [Reproduce the Lean check](VERIFY.md) · [Original paper of 1959](https://doi.org/10.1007/BF02063286)

[![Six lines through one point of ordinary space turn from an even spread into three piles at right angles. The sum of the 15 angles between them grows from 952 to 1080 degrees.](figures/six-lines.gif)](ONE_PAGER.md)

**Status.** Lean has checked the two families. The other results are written proofs, partly with computer checks. No mathematician has reviewed the work yet. The full conjecture is still open. [What remains open](#scope-and-open-questions)

## Facts

| | |
|---|---|
| Kind of publication | Independent publication by [@muhuuh](https://github.com/muhuuh), with Claude. It is not part of the Left to Solve collection. |
| Dates | [Results 1, 2 and 3](#statement) were proved on 22 December 2026, results 4 and 5 on 24 December 2026. |
| Size of the Lean part | [`Final.lean`](lean/Final.lean), 2,244 lines (result 5), and [`Theorem4.lean`](lean/Theorem4.lean), 2,082 lines (result 4). Each needs only Mathlib. |
| Build | 79 s and 104 s on a laptop with a prebuilt Mathlib (Lean 4.33.1) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |

**What is checked where**

| Status | Claims |
|---|---|
| Checked by Lean | Results 4 and 5, in every dimension. Also that the bound is attained. [All fifteen theorems](lean/README.md#what-is-proved) |
| Written proof with computer checks | Result 1 (interval arithmetic, two separate programs) and result 3 (two certificates in exact arithmetic) |
| Written proof | Result 2, which uses result 1, and the case of at most $2d$ lines |

## Statement

Write $N=dk+r$ with $0\le r<d$. Then $d$ piles that are as equal as possible contain $T_d(N)=d\ k(k-1)/2+rk$ pairs of equal lines. The conjecture says that the sum of all pairwise angles is at most

$$
90^\circ\cdot\Bigl(\frac{N(N-1)}2-T_d(N)\Bigr).
$$

| | Result | Found |
|---|---|---|
| **1** | For $4\le d\le52$ the conjecture holds for all $N$ divisible by $d$, also in the form for measures and with a complete list of all best arrangements | 22 December 2026, **new**, the bound and the complete list |
| **2** | For $4\le d\le52$ the conjecture holds for all $N\ge N_0(d)$, so only finitely many $N$ are left open in each of these dimensions | 22 December 2026, **new** |
| **3** | In $\mathbb R^4$ the conjecture holds for all $N\le12$. In every dimension it holds for all $N\le2d$ | 22 December 2026, **new** for $d\ge4$, except at most $d+2$ lines, which were known |
| **4** | In every dimension the bound holds for $d$ mutually orthogonal lines, each repeated at least $3.5(m-1)$ times, and $m$ further lines in any position | 24 December 2026, **new** for $d\ge4$ |
| **5** | In every dimension and for every $N$ the bound holds if all lines are spanned by vectors with nonnegative coordinates in one common orthonormal basis. It also holds for any lines inside mutually orthogonal planes and lines, together with any number of copies of one more line | 24 December 2026, **new** for $d\ge4$. We found the case of at most two nonzero coordinates in one common basis on 22 December 2026, and [B. Stone published it first](#prior-work-and-credits) |

"New" means that, by our own work log, no proof was public when we found ours. For the multiples in dimensions 4 to 24, and for up to $2d$ lines, others published a proof one day before us, which we have not checked. [Dates, searches and exceptions](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md#what-can-be-credited-to-this-work)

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

L. Fejes Tóth asked the question in [1959](https://doi.org/10.1007/BF02063286). The plane was settled by [F. Fodor, V. Vígh and T. Zarnócz](https://doi.org/10.1007/s00013-015-0847-1) and by [D. Bilyk and R. W. Matzke](https://arxiv.org/abs/1801.07837), three-dimensional space by [S. Chen, Y. Hu and Z.-F. Xu](https://github.com/ZhefengXu/On-the-Fejes-Toth-problem-in-dimension-three). Result 3 uses their method, and result 1 starts from their theorem. The cases of d + 1 and d + 2 lines in every dimension were known from [M. Pelteshki and teammates](https://github.com/mpelteshki/climbing-to-the-frontier) (September 2026) and [S. Fujita](https://doi.org/10.6084/m9.figshare.35453830.v1) (21 December 2026, with all best arrangements). We found the bound for lines with at most two nonzero coordinates in one common basis on 22 December 2026, by our own work log. [B. Stone](https://github.com/blakestone-x/math) published this case first, later that day, with all best arrangements. [All references](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md#references)

[@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents wrote the Lean proofs and these pages, including the written proofs. [Contributors](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md#contributors)

To cite this work, use the [citation file](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/CITATION.cff).
