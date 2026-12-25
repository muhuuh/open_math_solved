# When does a sum of distances never change?

[Homepage and animation](README.md) · [Full mathematical proof](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md) · [Verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md)

**Walk around a circle and keep adding up powers of your distances to some fixed points. If the total never changes, how must the points be arranged?** In 2012, Nikolai Nikolov and Rafael Rafailov conjectured that at the right power there is only one answer, a regular polygon around the same centre. The conjecture is true. This page works through a small example by hand and shows the idea of the proof.

## Three points and the number 99

Take an equilateral triangle whose corners are at distance 1 from the centre. Walk around the circle of radius 2, and use the fourth power of the distances.

Start right behind one corner. The distance to this corner is $1$. For the other two corners, the square of the distance is $7$. So the sum of the fourth powers is

$$
1^2+7^2+7^2=1+49+49=99 .
$$

On the opposite side of the circle, the squares of the distances are $9$, $3$ and $3$, and

$$
9^2+3^2+3^2=81+9+9=99 .
$$

The total is 99 at every other place too. Now move one corner by 15 degrees along its circle. The total swings between 86.35 and 111.65.

![Left: a point walks around an equilateral triangle and a slightly changed triangle. Right: the sum of the fourth powers of the distances during the walk. It stays at 99 for the equilateral triangle and swings between 86 and 112 for the other one.](figures/walk.png)

## Why the power matters

At the power 2 a constant sum is easy to get. It only needs the centre of gravity of the points to be in the centre of the circle, and many arrangements do that. The higher the power, the more conditions the points must meet.

| Points | Powers with a constant sum | Example at the last of these powers |
|---|---|---|
| Regular triangle | 2, 4 | 99 at the power 4 |
| Square | 2, 4, 6 | 980 at the power 6 |
| Regular pentagon | 2, 4, 6, 8 | 9605 at the power 8 |
| Regular n-gon | 2, 4, …, 2n − 2 | |

The numbers belong to polygons with corners at distance 1 and a walk at distance 2. At even powers above 2n − 2, the sum for a regular n-gon is not constant any more. So 2n − 2 is the strictest test that n points can pass.

**The theorem says that at this power nothing else passes.** Not one other arrangement of n points works, for any n, whether the points lie inside the circle, on it or far outside.

At a lower power there are others. Take the equilateral triangle and add its centre as a fourth point. At the power 4, the centre adds $2^4=16$ everywhere, so the total is $115$ all the way round. For four points the strictest power is 6, and there this arrangement fails.

## What was known

Nikolov and Rafailov proved their conjecture for three points, and for any number of points that all have the same distance from the centre. In 2017, N. Bosuwan and P. Ruengrot showed that it says the same as a system of equations. In November and December 2026, others published proofs for up to 18 points and, on 9 December, for up to 606 points. [Details](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/HISTORY.md#related-work-by-others)

## What is proved here

**The conjecture is true for every number of points and for every circle.** The points may lie inside the circle, on it or outside, near the centre or far away. The proof has been public since 10 December 2026. It is the first complete proof that we know of.

## What remains open?

For the conjecture itself, nothing. A short proof would be welcome. Ours needs large tables of numbers that no human wants to check by hand.

## Why it is hard to prove

For three points you can solve the problem on one page. [Here is the proof](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#three-points-complete). For 100 points there are 200 unknown coordinates and 99 equations of very high degree.

If all points had the same distance from the centre, the equations would become simple. The difficulty is a mixture of near and far points whose contributions might cancel each other in a complicated way. One has to show that this never happens.

## The idea: look at two points at a time

The proof combines the 99 equations in one clever way, so that the result is a sum over all pairs of points. This sum must be zero.

- Two points at the **same** distance from the centre contribute zero or more.
- Two points at **different** distances contribute more than zero. This is the heart of the proof.

A sum of such numbers is zero only if there is no pair of the second kind. So all points have the same distance from the centre, and the simple case finishes the proof.

![Contribution of one pair of points for n = 12, for every angle between them. The nearer point lies on the circle of the walk. At equal distances the curve touches zero. If the other point is 10 percent farther out it never falls below 7.2, at 15 percent never below 17.1.](figures/pairs.png)

The picture shows the contribution of one pair for 12 points. If the two distances are equal, the curve touches zero at eleven angles. As soon as one point is a little farther out, the whole curve lifts off.

## How to check infinitely many cases

"More than zero" has to be proved for every number of points, all distances and all angles.

- **Up to 30 points** the computer checks one table of whole numbers for each n.
- **From 31 points on** the pairs are sorted into three kinds. Very unequal distances and very large distances are settled by direct estimates. For the rest, the sums are close to integrals, with an error that is known exactly. The integrals no longer depend much on n, so finitely many checks are enough for all n.

## What is it good for?

It is basic research. Sums of powers of distances are called *Riesz potentials*. With other powers they describe, for example, the electric potential of a few point charges. The theorem says that, once you know the number of points, one such sum along a single circle is enough to recognise a regular polygon. You do not have to see the points.

## How sure can you be?

Every step of the proof, every estimate and every table has been checked by Lean, a program that accepts a proof only if each step follows from the previous ones. You need to trust two things: Lean itself, and that the formal statement says what this page says. The [statement](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L166) has only a few lines. You can [repeat the check](VERIFY.md). No mathematician has reviewed these pages yet.

## A question to take along

Fewer points can never give a constant sum at the power 2n − 2, except when all of them sit in the centre. Can you see why this follows from the theorem? [Answer](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md#three-additions)

[Back to the homepage](README.md) · [Full mathematical proof](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/PROOF.md)
