# The Lih–Wang permanent conjecture · One coin for everybody, or one coin each?

[Dedicated edition with animation](https://github.com/muhuuh/lih-wang-permanent) · [Full mathematical proof](https://github.com/muhuuh/lih-wang-permanent/blob/main/part0_intro.md) · [Verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/lih-wang-permanent/blob/main/HISTORY.md)

Six people each pick one of six chairs without talking. They win if nobody picks the same chair as somebody else. They have agreed on a plan, but a coin decides whether to follow it or to pick at random. **Is one coin for the whole group always at least as good as one coin each?**

Say the plan gives each of three pairs two chairs of its own, and each person picks one of the two at random. With one fair coin for the whole group, they win in 7.02 % of all cases. With one coin each, it is only 2.34 %. In 1982, K.-W. Lih and E. T. H. Wang conjectured that the common coin is never worse, for any number of people and for every plan that makes all chairs equally popular, as long as the coin chooses the plan at most half of the time.

For a doubly stochastic matrix $A$ of order $n$ and the matrix $J$ with all entries $1/n$ this says

$$
\mathrm{per}\bigl((1-t)J+tA\bigr)\ \le\ (1-t)\ \mathrm{per}\ J+t\ \mathrm{per}\ A\qquad(0\le t\le\tfrac12).
$$

Others have proved it for $n=3$ and $n=4$. **We prove it for every order $n\ge10400$, and for the orders 6, 7, 8, 9, 10 and 11, for all doubly stochastic matrices.**

**New in this work** ([what "new" means](#statement))

- **Every order $n\ge10400$**, for all matrices. This is the first proof that we know of with an explicit size from which on the conjecture holds.
- **The orders 6, 7, 8, 9, 10 and 11**, for all matrices. For the orders 6 to 10 this comes with the complete answer when the two sides are equal.
- **All matrices far from $J$**, for every order from 8 up, and **all matrices close to $J$**, for every order from 11 up.
- **Fifteen classes of matrices in between**, for example all matrices without large entries, all matrices without small entries, and all matrices of order 22 or more with at most four different rows.

We found all of these proofs ourselves, between 22 and 24 December 2026.

[One-pager for a general audience](ONE_PAGER.md) · [How to check the results](VERIFY.md)

[![Six people choose among six chairs. With one coin for the whole group the chance that all chairs are different grows along a straight line. With one coin each it stays below that line.](figures/coins.gif)](ONE_PAGER.md)

**Status.** The proofs are written proofs with computer checks. A second AI agent read every proof and recomputed the main numbers. They are not checked in Lean yet, and no mathematician has reviewed them. For general matrices the orders from 12 up to 10,399 are still open. [What remains open](#scope-and-open-questions)

## Facts

| | |
|---|---|
| Kind of publication | Independent publication by [@muhuuh](https://github.com/muhuuh), with Claude and OpenAI Codex. It is not part of the Left to Solve collection. |
| Dates | The orders 6 to 10 were proved on 22 and 23 December 2026 and order 11 on 24 December. All large orders were proved on 23 December with a first explicit size and on 24 December with 10,400. [All dates](https://github.com/muhuuh/lih-wang-permanent/blob/main/HISTORY.md#dates-of-our-own-work) |
| Proofs | [An introduction and eight parts](https://github.com/muhuuh/lih-wang-permanent#map-of-the-files) and [24 pages](https://github.com/muhuuh/lih-wang-permanent/tree/main/proofs) on the classes and tools |
| Programs | [Python programs and certificates](https://github.com/muhuuh/lih-wang-permanent/tree/main/programs) |

**What is checked where**

| Status | Claims |
|---|---|
| Written proof, and exact identities checked with whole numbers and fractions | The orders 6 to 10, the identities for order 11 and the part near $J$ |
| Written proof, and scalar comparisons by programs with rounding in the safe direction or with a safety margin | The large orders, the part far from $J$ and the rest of order 11, with two independent programs for the main comparisons |
| Written proof, partly with programs | The fifteen classes. [Which program checks which class](https://github.com/muhuuh/lih-wang-permanent/blob/main/VERIFY.md#the-classes-in-between) |

## Statement

Two numbers measure the distance from $J$: $v(A)$, the sum of the squares of all entries of $A-J$, and the entropy $H(A)$ defined in the [introduction](https://github.com/muhuuh/lih-wang-permanent/blob/main/part0_intro.md#01-the-question).

| | Result | Found |
|---|---|---|
| **1** | The conjecture holds for every order $n\ge10400$, for all $A$ and all $t$ | 24 December 2026, **new**: the first explicit size that we know of |
| **2** | It holds for the orders 6, 7, 8, 9, 10 and 11, for all $A$ and all $t$. For the orders 6 to 10 and $0\lt t\le\frac12$ equality holds only for $A=J$ | 22 to 24 December 2026, **new** |
| **3** | Far from $J$: for every $n\ge8$ it holds if $H(A)$ is at least a number between 1.452 and 1.803 | 23 December 2026, **new** |
| **4** | Near $J$: for every $n\ge11$ it holds if $v(A)$ is at most a number between .341 and .457 | 23 and 24 December 2026, **new** |
| **5** | It holds for fifteen classes of matrices in between. [List of the classes](https://github.com/muhuuh/lih-wang-permanent#the-results) | 23 and 24 December 2026, **new** |

"New" means that, in our searches up to 24 December 2026, we found no earlier proof. [Dates, searches and overlaps](https://github.com/muhuuh/lih-wang-permanent/blob/main/HISTORY.md#what-can-be-credited-to-this-work)

## Proof at a glance

1. **Orders 6 to 11.** Two inequalities at $t=\frac12$ are enough. Each of them follows from an exact identity whose other side is an average of squares, multiplied by factors that cannot be negative. At order 11 the identities cover the matrices in the middle, and the parts far from $J$ and near $J$ cover the others. [Part 1](https://github.com/muhuuh/lih-wang-permanent/blob/main/part1_orders_6_to_8.md) · [Part 2](https://github.com/muhuuh/lih-wang-permanent/blob/main/part2_order_9.md) · [Part 3](https://github.com/muhuuh/lih-wang-permanent/blob/main/part3_order_10.md) · [Part 8](https://github.com/muhuuh/lih-wang-permanent/blob/main/part8_order_11.md)
2. **Far from J.** The left side is an average over random partial matchings, which a local argument bounds by $H(A)$. The permanent of $A$ itself grows faster. [Part 4](https://github.com/muhuuh/lih-wang-permanent/blob/main/part4_far_from_J.md)
3. **Near J.** The left side is expanded in powers of $A-J$. Exact certificates control the first terms, theorems of Banach and of Carlen, Lieb and Loss the others. [Part 5](https://github.com/muhuuh/lih-wang-permanent/blob/main/part5_near_J.md)
4. **Large orders.** The random permutation with the largest entropy whose probabilities are $A$ gives a lower bound for the permanent. A few columns come first, and the others are revealed one at a time. The average over all orders of these columns gives enough for every matrix. [Part 6](https://github.com/muhuuh/lih-wang-permanent/blob/main/part6_large_orders.md)
5. **The classes in between.** The same entropy and other lower bounds are compared with a number that is enough for all $t$. [Part 7](https://github.com/muhuuh/lih-wang-permanent/blob/main/part7_classes.md)

## Scope and open questions

For general matrices the orders $12\le n\lt10400$ are open. For these orders the conjecture is proved far from $J$, near $J$ and for the fifteen classes. The next steps are a proof for all orders without a gap, and a check of the proofs in Lean.

## Prior work and credits

K.-W. Lih and E. T. H. Wang asked the question in 1982 and answered it for order 3. Order 4 was settled by [K. Udayan and K. Somasundaram](https://doi.org/10.1515/spma-2024-0006) and by [Y. Lavi](https://yair-lavi.com/mincs-list/conjecture-34), with a [proof in Lean](https://github.com/KalleNikula-Gill/math-results) by K. Nikula-Gill. [Two](https://hexagonmath.org/pdf/2611.01331v1) [texts](https://hexagonmath.org/pdf/2611.01376v1) of November 2026 claim order 5. The abstract of [a text of 2023](https://arxiv.org/abs/2312.00464) says that order 6 is proved. The theorem in the text has extra conditions and covers only $t\le.2164$. [K. A. Kopotun](https://doi.org/10.1016/0024-3795%2894%2900228-2) has the positive semidefinite matrices. [C. Davis](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/minc) states the conjecture for all sufficiently large orders, and the idea to use a random matching far from $J$ goes back to a public text by the same author. [All references](https://github.com/muhuuh/lih-wang-permanent/blob/main/part0_intro.md#references)

[@muhuuh](https://github.com/muhuuh) chose the problem and directed the work. Claude agents and OpenAI Codex wrote the proofs and programs. Claude agents wrote these pages. [Contributors](https://github.com/muhuuh/lih-wang-permanent/blob/main/HISTORY.md#contributors)

To cite this work, use the [citation file](https://github.com/muhuuh/lih-wang-permanent/blob/main/CITATION.cff).
