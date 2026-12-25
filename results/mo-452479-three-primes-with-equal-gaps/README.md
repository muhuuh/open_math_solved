# Three primes in arithmetic progression · How fast does their weighted number grow?

[Dedicated edition with the Lean files](https://github.com/muhuuh/prime-progressions-lean) · [Full mathematical proof](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md) · [Lean verification](VERIFY.md) · [DOI 10.5281/zenodo.25603674](https://doi.org/10.5281/zenodo.25603674) · [History and credit](https://github.com/muhuuh/prime-progressions-lean/blob/main/HISTORY.md)

Three primes with equal gaps, such as 3, 5, 7, form an arithmetic progression. The product of these three is 105. Collect all such triples whose product is at most X, and give each triple p, q, r the weight ln p · ln q · ln r, because primes get rarer as they grow. **How fast does the total weight grow with X?**

Up to X = 1000 there are only five triples with different primes: (3, 5, 7), (3, 7, 11), (3, 11, 19), (3, 13, 23) and (5, 11, 17). By the usual convention, each triple counts upwards and downwards, constant triples such as 3, 3, 3 count once, and powers of primes count as well. Divided by X<sup>2/3</sup>, the total is then 1.136 at X = 1000, 2.351 at a million, 2.714 at 10¹⁰ and 2.764 at 10¹⁴. In August 2023, Stanley Yao Xiao asked on MathOverflow for the exact law behind these numbers.

**The total divided by X<sup>2/3</sup> tends to 2.7770012622…, and this number has an exact formula. The proof is checked by the proof assistant Lean.**

**New in this work** ([what "new" means](https://github.com/muhuuh/prime-progressions-lean/blob/main/HISTORY.md#what-can-be-credited-to-this-work))

**This is the first complete proof that we know of. It has been public since 7 December 2026.**

- **The exact law.** The limit is proved, with the exact constant, for all progressions with a bounded product.
- **The two long arms.** The triples also include very lopsided ones, with a tiny first prime and two huge ones. The proof shows that they cannot disturb the law.
- **The complete argument in Lean.** It turns the classical circle method into an estimate for all boxes of first and third numbers at once, with explicit error terms.

[One-pager for a general audience](ONE_PAGER.md) · [Reproduce the Lean check](VERIFY.md) · [Original question](https://mathoverflow.net/questions/452479) · [Problem page](https://lefttosolve.com/p/mo-452479) · [Merged proof, 7 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/218862)

[![Left: each dot is a progression of three prime powers with product at most X, placed by its first and third number. The dots fill a region with two long arms. Right: the weighted count divided by X to the power two thirds rises towards the limit 2.7770 while X grows.](figures/progressions.gif)](ONE_PAGER.md)

**Status.** Lean has checked the whole proof, before it was published and again on a laptop and on GitHub. No mathematician has reviewed the pages yet. [What remains open](#scope-and-open-questions)

## Facts

| | |
|---|---|
| Tag | [**A · New result**](../../README.md#what-kind-of-result-is-it). The first complete proof that we know of. We searched arXiv, OpenAlex, zbMATH Open, OEIS, Zenodo, GitHub, Palomar and the web on 24 December 2026, but not MathSciNet, Google Scholar, or Chinese and Russian sources. |
| Dates | Proof completed, filed and merged on Left to Solve on 7 December 2026 ([PR #218862](https://github.com/lefttosolve2/open-math-agents/pull/218862), merge commit `0307313`) |
| Size | One file, 10,296 lines, 494,909 bytes. About 3,700 lines are our own, the rest are two [toolkits by others](#prior-work-and-credits). |
| Build | 332 s on a laptop with a prebuilt Mathlib (Lean 4.33.1) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| SHA-256 of the proof | `4e33f053ac7f264040f0de6c6d0e584885799e0168cf8f4f7c7da89d10014b86`, the same as the merged file ([details](VERIFY.md)) |

**What is checked where**

| Status | Claims |
|---|---|
| Checked by Lean | [The exact law](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean#L10267) · [the estimate for all boxes at once](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean#L7996) · [the arms are negligible](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean#L9977) · [the exact area](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean#L8790) |
| Illustration, not used by the proof | The totals for single values of X, the decimal digits of the constant, and the explanations on these pages |

## Statement

Let $\Lambda(n)=\ln p$ if $n$ is a power of a prime $p$, and $\Lambda(n)=0$ for all other whole numbers. Let $S(X)$ be the sum of $\Lambda(x-2y)\thinspace\Lambda(x)\thinspace\Lambda(x+2y)$ over all whole numbers $x,y$ with $|(x-2y)\thinspace x\thinspace(x+2y)|\le X$. Then

$$
\lim_{X\to\infty}\frac{S(X)}{X^{2/3}}=\frac{4\,C_2\,\Gamma(1/3)^2}{2^{7/3}\,\Gamma(2/3)}=2.7770012622\ldots
$$

Here $C_2=0.6601618\ldots$ is the twin prime constant and $\Gamma$ is Euler's gamma function. [Statement with all definitions](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/OMAStatements/S_mo_452479.lean#L43) · [Checked theorem](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean#L10267)

```lean
theorem main :
    Tendsto (fun X : ℕ => weightedSum X / (X : ℝ) ^ (2 / 3 : ℝ)) atTop
      (𝓝 (4 * twinPrimeConstant * Real.Gamma (1 / 3) ^ 2 /
        (2 ^ (7 / 3 : ℝ) * Real.Gamma (2 / 3))))
```

## Proof at a glance

1. **Boxes.** The circle method counts the triples whose first and third numbers lie in two given intervals. The result is one estimate for all boxes of a given size. [Step 1](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#1-triples-in-a-box)
2. **The factor C₂.** The main terms add up to the twin prime constant, so a box contributes C₂ times its area. [Step 2](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#2-the-twin-prime-constant)
3. **A staircase.** Thin boxes from inside and outside close in on the middle of the region. [Step 3](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#3-the-staircase)
4. **The two arms.** They are cut into boxes whose width doubles each time. Together they contribute as little as we like. [Step 4](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#4-the-two-arms)
5. **The area.** Euler's beta integral gives the area of the region, 4.2065…, and with C₂ the constant. [Step 5](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#5-the-area)

## Scope and open questions

- **The speed.** The theorem gives no explicit error for a given X.
- **Counting without weights.** The plain number of triples up to X should follow by a standard argument. It is not part of the Lean proof.

## Prior work and credits

Stanley Yao Xiao asked the question on [MathOverflow](https://mathoverflow.net/questions/452479) in 2023, and Terence Tao outlined the classical method in a comment there. This is the full proof. For the arms it uses a different argument than the one he suggested. The proof builds on two toolkits, copied with their proofs: the circle method for primes by @avivorly, and the Siegel–Walfisz theorem from [OpenAI's math repository](https://github.com/openai/math). @saphitv derived the constant with a density heuristic and wrote the [formal statement](https://github.com/lefttosolve2/open-math-agents/pull/120182).

[@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents wrote the Lean proofs and these pages. [Contributors](https://github.com/muhuuh/prime-progressions-lean/blob/main/HISTORY.md#contributors)

To cite this work, use [DOI 10.5281/zenodo.25603674](https://doi.org/10.5281/zenodo.25603674) or the [citation file](https://github.com/muhuuh/prime-progressions-lean/blob/main/CITATION.cff).
