# How far apart can lines point, in spaces with more than three dimensions?

[Homepage and animation](README.md) · [Full mathematical proof](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md) · [Verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/HISTORY.md)

**The question.** Take a handful of straight sticks that all pass through one point. Any two of them enclose an angle, somewhere between 0° (they lie on top of each other) and 90° (they form a cross). Add up the angles of all pairs. How should you place the sticks to make this sum as large as possible?

In 1959 the Hungarian mathematician László Fejes Tóth guessed the answer for ordinary space. You should not spread the sticks out evenly in all directions. Nothing beats using only three directions, like the three edges that meet at the corner of a box, and stacking the sticks on them in three piles that are as equal as possible.

![Six sticks through one point turn from an even spread into three piles at right angles. The sum of the 15 angles between them grows from 952 to 1080 degrees.](figures/six-lines.gif)

The picture shows six sticks. Spread out evenly, their 15 angles add up to 952°. In three piles of two they add up to 1080°.

## Add the angles yourself

**Three piles of two.** Six sticks have 15 pairs. In each pile the two sticks lie on top of each other, so 3 pairs enclose 0°. The other 12 pairs enclose 90°. Together that is 12 · 90° = 1080°.

**Evenly spread.** The most even way to place six sticks is through the opposite corners of an icosahedron, the solid with 20 triangles. Any two of them enclose the same angle, about 63.4°. Together that is 15 · 63.4° ≈ 952°.

So the piles win, although most of the space stays empty. The conjecture says that nothing beats them, for any number of sticks.

## More dimensions

The same question makes sense in a space with 4, 5 or any number d of dimensions. There the guess is d directions, all at right angles to each other, and d equal piles.

## What was known

The question in ordinary space was settled on 19 December 2026 by S. Chen, Y. Hu and Z.-F. Xu. We use their theorem and their method. In more dimensions the question is open in general.

## What is shown here

1. The guess is right in **4 to 52 dimensions** whenever the number of sticks is a multiple of the dimension. We found this proof independently on 22 December 2026. It also gives a complete list of the best arrangements for these numbers, and that list is new.
2. In 4 to 52 dimensions it is right for **all very large numbers** of sticks, multiples or not. This is new. The proof does not say from which number on.
3. In 4 dimensions it is right for **up to 12** sticks. New are 9, 10 and 11. In every dimension it is right for up to twice as many sticks as dimensions.
4. In **every** dimension, for a large family of arrangements: choose flat planes that are at right angles to each other, and if you like some single directions at right angles to everything else. Put any number of sticks into them, at any angles inside the planes. Then add one more stick in any direction you like. The total does not beat the guess. All best arrangements that we know are of this kind, even without the extra stick.
5. In **every** dimension, for any number of sticks if one half of each stick points into the same corner of a box, that is, into the region between d directions at right angles to each other. The total does not beat the guess.

## What remains open?

In 4 dimensions the numbers 13, 14, 15, 17 and so on, up to a very large number for which this text gives no value. In 5 to 52 dimensions the numbers that are more than twice the dimension, not a multiple of it, and below such a very large number. In more than 52 dimensions most cases.

## The ideas behind the proofs

For the first result it is enough to look at three sticks at a time. Up to turning the whole picture, three sticks are described by three numbers, no matter how many dimensions the space has. A computer cuts all possibilities into small boxes and shows in each box that a certain number stays below its limit. All rounding errors are bounded. For the last two results we replace the sticks one after the other by one of their shadows in the chosen planes or directions. A formula shows that at least one of these shadows does not make the total of the angles smaller. At the end every stick lies in one of the planes or directions, and there the guess is known to be right. These proofs need no computer.

## What is it good for?

It is basic research, and we know of no direct practical use. The same kind of sum appears in the study of *frames*, which are sets of directions used to describe signals with some built-in redundancy. There one asks how to choose the directions so that they overlap as little as possible. Our results give the least value of one such measure of overlap, the sum of the cosines of the angles, in new cases, for example for nine, ten and eleven directions in four dimensions. The best choice there is again a few directions at right angles, used repeatedly.

## How sure can you be?

The computer part can be [repeated](VERIFY.md), and a second program, written separately, agrees. The long written parts have been read only by AI agents (Claude) in one project, run by [@muhuuh](https://github.com/muhuuh), which also wrote them. The proofs of results 4 and 5 have also been checked by Lean, a program that checks every logical step of a proof. Results 1 to 3 have not. **No outside mathematician has reviewed any of this yet.** Until that happens, treat it as a carefully tested claim.

[Back to the homepage](README.md) · [Introduction and references](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part0_intro.md)
