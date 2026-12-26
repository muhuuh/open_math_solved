# The Nikolov–Rafailov conjecture · When does a sum of distances never change?

[Dedicated edition with all Lean files](https://github.com/muhuuh/nikolov-rafailov-lean) · [Full mathematical proof](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md) · [Lean verification](VERIFY.md) · [DOI 10.5281/zenodo.25603672](https://doi.org/10.5281/zenodo.25603672) · [History and credit](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md)

Choose n points in the plane and walk once around a circle. All the way, measure your distance to each of the n points, raise it to the power 2n − 2, and add up the results. **If this sum never changes, must the n points be the corners of a regular polygon, with the same centre as your circle?**

For three points the power is 4. Take an equilateral triangle whose corners are at distance 1 from the centre, and walk around the circle of radius 2. The sum is 99 everywhere. Move one corner by 15 degrees, and the sum swings between 86.3 and 111.7. In 2012, Nikolai Nikolov and Rafael Rafailov conjectured that only the regular polygon keeps the sum constant, for any number of points.

**The conjecture is true, for every number of points and every circle. The proof is checked by the proof assistant Lean.**

**New in this work** ([what "new" means](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md#what-can-be-credited-to-this-work))

**This is the first complete proof that we know of. It has been public since 9 December 2026.**

- **The conjecture for every number of points**, wherever the points lie: inside the circle, on it or outside, at equal or different distances from the centre.
- **The system of equations behind it**, for every number of unknowns, also when some of them are equal. This answers MathOverflow question 234062.

[One-pager for a general audience](ONE_PAGER.md) · [Reproduce the Lean check](VERIFY.md) · [Original question](https://mathoverflow.net/questions/234062) · [Problem page](https://lefttosolve.com/p/mo-234062) · [All 104 original files](https://github.com/lefttosolve2/open-math-agents/tree/d1b39b16f2d492afb397865e6860fd41f756d8ab)

[![A point walks around a circle. For the equilateral triangle the sum of the fourth powers of the distances stays at 99. For a triangle with one corner moved by 15 degrees the sum goes up and down between 86.3 and 111.7.](figures/walk.gif)](ONE_PAGER.md)

**Status.** Lean has checked the whole proof, file by file in December and all files together on a laptop and on GitHub. No mathematician has reviewed the pages yet. [What remains open](#scope-and-open-questions)

## Facts

| | |
|---|---|
| Tag | [**A · New result**](../../README.md#what-kind-of-result-is-it). The first complete proof that we know of. We searched GitHub, arXiv, Zenodo, Palomar, OpenAlex and the web on 24 December 2026, but not MathSciNet, Google Scholar, or Chinese and Russian sources. |
| Dates | The proof was found between 7 and 9 December 2026. The [first part](https://github.com/lefttosolve2/open-math-agents/pull/228662) was submitted to Left to Solve on 8 December and the [last part](https://github.com/lefttosolve2/open-math-agents/pull/238412) on 9 December 2026, 12:53 UTC. All parts were merged by 10 December, 01:32 UTC. The short step from the circle to the equations, known since 2017, was added in Lean on 24 December. |
| Size | 104 original files, together with the final theorems about 310,000 lines. Most of them are numerical certificates. |
| Build | 8 h 46 min of compile time on a laptop with a prebuilt Mathlib (Lean 4.33.1), 25 minutes on GitHub in 73 parts |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |

**What is checked where**

| Status | Claims |
|---|---|
| Checked by Lean | [The conjecture](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L166) for every n ≥ 3 · [the system of equations](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/System.lean#L81) for every n · [the version in which points may coincide](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L137) · [fewer points can never give a constant sum](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L275) |
| Illustration, not used by the proof | The numbers in the examples and the explanations on these pages |

## Statement

**Let $a_1,\ldots,a_n$ be $n\ge3$ different points in the plane, and let $c$ be the centre of a circle with radius $\rho\gt0$. If the sum**

$$
|z-a_1|^{2n-2}+|z-a_2|^{2n-2}+\cdots+|z-a_n|^{2n-2}
$$

**is the same for every point $z$ of this circle, then $a_1,\ldots,a_n$ are the corners of a regular $n$-gon with centre $c$.**

[Lean theorem](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L166) · [Definition of the regular polygon](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L160)

```lean
theorem conjecture (n : ℕ) (hn : 3 ≤ n) (W : Finset ℂ) (hW : W.card = n) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∃ K : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = K) :
    ∃ u : ℂ, u ≠ 0 ∧ W = regularPolygon n c u
```

## Proof at a glance

1. **From the walk to equations.** A sum that never changes gives n − 1 equations for the points. [Step 1](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#1-from-the-constant-sum-to-equations)
2. **From n points to two points.** With suitable weights, the equations become a sum over all pairs of points that must be zero. If two points at different distances from the centre always contribute more than zero, all points have the same distance. [Step 2](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#2-from-n-points-to-two-points)
3. **Up to 30 points.** For each n, Lean checks with whole numbers that a certain matrix is positive. [Step 3](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#3-up-to-30-points)
4. **From 31 points on.** Very unequal pairs and very large distances are settled by direct estimates. For all other pairs, theorems of Schoenberg and of Carathéodory and Fejér leave two inequalities, which are compared with integrals. [Step 4](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#4-from-31-points-on)
5. **From equal distances to the polygon.** The equations then say that the points are the n solutions of $z^n=d$ for one number $d$. [Step 5](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#5-from-equal-distances-to-the-polygon)

## Scope and open questions

For the conjecture itself, nothing is open. A short proof would be welcome.

## Prior work and credits

N. Nikolov and R. Rafailov stated the conjecture in [2012](https://arxiv.org/abs/1211.2975) and proved it for three points and for points at equal distances from the centre. N. Bosuwan and P. Ruengrot showed in [2017](https://doi.org/10.2306/scienceasia1513-1874.2017.43.267) that it says the same as the system of equations. Suracha Bosunoi asked for the solution of the equations on [MathOverflow](https://mathoverflow.net/questions/234062) in 2016. Y. Shmalo ([up to 18 points](https://doi.org/10.5281/zenodo.24787840), 3 December 2026) and T. Khandhawit ([up to 606 points](https://arxiv.org/abs/2612.15239), 9 December 2026) published partial results. Three complete proofs by others followed ours on 15 and 17 December, and one of them, by [AFTD](https://github.com/rainwangphy/aftd-platform), was the first to contain the statement on fewer points. [All links](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md#related-work-by-others)

[@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents and OpenAI Codex wrote the Lean proofs. Claude agents wrote these pages. [@MBMMurad](https://github.com/lefttosolve2/open-math-agents/pull/118053) wrote the formal statement of the equations. [Contributors](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md#contributors)

To cite this work, use [DOI 10.5281/zenodo.25603672](https://doi.org/10.5281/zenodo.25603672) or the [citation file](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/CITATION.cff).
