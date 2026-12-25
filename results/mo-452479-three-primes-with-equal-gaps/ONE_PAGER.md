# How often do three primes with equal gaps have a small product?

[Homepage and animation](README.md) · [Full mathematical proof](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md) · [Verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/prime-progressions-lean/blob/main/HISTORY.md)

**Take three primes with equal gaps, such as 3, 5, 7, and multiply them. How many such triples have a product of at most X, and how does this grow with X?** The primes themselves look random. Yet if every triple gets the right weight, the total follows one exact law. This page works through small numbers by hand and shows where the law comes from.

## The first triples

| Triple | Gap | Product | Weight |
|---|---:|---:|---:|
| 3, 5, 7 | 2 | 105 | 3.441 |
| 3, 7, 11 | 4 | 231 | 5.126 |
| 3, 11, 19 | 8 | 627 | 7.757 |
| 3, 13, 23 | 10 | 897 | 8.835 |
| 5, 11, 17 | 6 | 935 | 10.934 |
| 3, 17, 31 | 14 | 1581 | 10.689 |
| 7, 13, 19 | 6 | 1729 | 14.696 |

The weight of a triple is the product of the three natural logarithms. For 3, 5, 7 it is ln 3 · ln 5 · ln 7 = 1.0986 · 1.6094 · 1.9459 = 3.441.

**Why weights?** Near a large number n, about one number in ln n is prime. Large primes are rare, so each of them gets the larger weight ln n, and the two effects balance. With these weights, primes behave on average as if they had density 1.

## A total by hand

Take X = 105. The full count also contains the constant triples 2, 2, 2 and 3, 3, 3. It treats powers of a prime like the prime itself, so 4, 4, 4 counts with the weight (ln 2)³. And it counts 3, 5, 7 in both directions. The total is

$$
(\ln2)^3+(\ln3)^3+(\ln2)^3+2\cdot\ln3\cdot\ln5\cdot\ln7=0.333+1.326+0.333+6.881=8.873 .
$$

For large X the constant triples and the prime powers hardly matter any more.

## The law

Divide the total by X to the power 2/3.

| X | Total weight | Divided by X<sup>2/3</sup> |
|---|---:|---:|
| 1,000 | 113.6 | 1.1358 |
| 1 million | 23,507 | 2.3507 |
| 10¹⁰ | 12,596,341 | 2.7138 |
| 10¹⁴ | 5,955,459,417 | 2.7643 |
| Limit | | **2.7770** |

![Left: each dot is one progression, placed by its first and third number. The dots fill a region with two long arms. Right: the total divided by X to the power two thirds rises towards 2.7770.](figures/progressions.png)

**The theorem says that the last column tends to 2.7770012622…, and it gives this number exactly.**

## Where the number comes from

The constant has two factors, an area and a correction for divisibility.

**The area.** Mark each triple as a dot, with its first number to the right and its third number upwards. The triples with product at most X fill the region under a curve. If you double all numbers in a triple, the product becomes eight times as large. So the shape of the region is always the same, and only its size grows, like X<sup>2/3</sup>. At size 1 its area is 4.2065…, although its two arms never end.

**The correction.** Primes avoid multiples of 2, 3, 5 and so on, and in a triple with equal gaps these conditions are linked. For the prime 3, three numbers chosen at random all avoid multiples of 3 with probability (2/3)³ = 8/27. For three numbers with equal gaps the probability is 2/9. The ratio is 3/4. In the same way the prime 5 gives 15/16 and the prime 7 gives 35/36.

$$
C_2=\frac34\cdot\frac{15}{16}\cdot\frac{35}{36}\cdot\frac{99}{100}\cdots=0.6601618\ldots
$$

This product over all odd primes is the twin prime constant. The prime 2 needs its own count. Together the effects give

$$
0.6601618\ldots\times4.2065\ldots=2.7770\ldots
$$

This explains the number, but it is not a proof. The heuristic treats primes as random, and they are not.

## What was known

Such counts of primes are studied with the circle method, which is about a hundred years old. When the question was asked in 2023, Terence Tao outlined in a comment how this method should give the answer. The value of the constant was predicted with the kind of reasoning shown above. We know of no complete proof before ours.

## What is proved here

**The law holds, with exactly this constant, for all triples with a bounded product.** This includes the lopsided triples with one tiny prime and two huge ones. The proof has been public since 7 December 2026.

## What remains open?

How fast the ratio approaches its limit. The theorem gives no error for a given X. The plain number of triples, without weights, should follow by a standard argument, but it is not part of our proof.

## The ideas behind the proof

**In a box.** Take all triples whose first number lies in one interval and whose third number lies in another. The proof turns this count into a sum of waves. For a few special wave lengths the primes swing in step, and these give C₂ times the area of the box. For all other wave lengths they cancel almost completely.

**In the whole region.** Boxes can be stacked like stairs to fill the middle of the region. The two long arms are the delicate part. There one prime is tiny and the other two are huge, as in 3, 100003, 200003, and the errors might pile up. The proof cuts the arms into boxes that double in width. It shows that the errors shrink fast enough and that the arms contribute almost nothing.

## What is it good for?

It is basic research. Patterns among the primes are one of the oldest themes of number theory, and three primes with equal gaps are among the simplest patterns. The usual theorems count them in regions without infinite arms. This proof shows one way to control the arms.

## How sure can you be?

Every step of the proof has been checked by Lean, a program that accepts a proof only if each step follows from the previous ones. You need to trust two things: Lean itself, and that the formal statement says what this page says. Someone else wrote that [statement](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/OMAStatements/S_mo_452479.lean#L43) before our proof existed. You can [repeat the check](VERIFY.md). No mathematician has reviewed these pages yet.

## A question to take along

Why does no triple of three different primes with equal gaps contain the number 2? [Answer](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md#two-conditions-that-differ)

[Back to the homepage](README.md) · [Full mathematical proof](https://github.com/muhuuh/prime-progressions-lean/blob/main/PROOF.md)
