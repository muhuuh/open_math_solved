# Is one coin for the whole group always at least as good as one coin each?

[Homepage and animation](README.md) · [Full mathematical proof](https://github.com/muhuuh/lih-wang-permanent/blob/main/part0_intro.md) · [Verification](VERIFY.md) · [History and credit](https://github.com/muhuuh/lih-wang-permanent/blob/main/HISTORY.md)

**The question.** Six people walk into a room with six chairs. Each of them picks a chair without talking to the others. They are lucky if all six chairs are different.

If everyone picks at random, there are 6 · 6 · 6 · 6 · 6 · 6 = 46,656 equally likely outcomes. In 720 of them all chairs are different. That is a chance of 1.5 %.

A plan can help. A plan tells each person with which probability to choose which chair. It has to be fair in one sense: added up over all people, every chair is equally popular. Now a coin decides whether the plan is used or the random pick. There are two ways to do this. **One coin each:** everyone tosses a coin in private, and some follow the plan while others pick at random. **One coin for all:** the group tosses one coin, and either all follow the plan or all pick at random.

In 1982, the mathematicians K.-W. Lih and E. T. H. Wang guessed that one coin for all is always at least as good, for any number of people and every plan, as long as the coin chooses the plan at most half of the time.

![Six people choose among six chairs. With one coin for the whole group the chance that all chairs are different grows along a straight line. With one coin each it stays below that line.](figures/coins.gif)

The picture shows the plan "three pairs, each pair with two chairs of its own". From left to right the coin chooses the plan more and more often. The line is one coin for all, the curve is one coin each.

## Try it yourself

**Three pairs.** With the plan alone each pair gets two different chairs with chance ½. So all six chairs are different with chance ½ · ½ · ½ = 12.5 %.

**One fair coin for all.** In half of all cases the group follows the plan, in the other half it picks at random. The chance is ½ · 12.5 % + ½ · 1.54 % = 7.02 %.

**One fair coin each.** Now a person takes each of the two chairs of the pair with probability ¼ + 1/12 = 1/3, and each of the other four chairs with probability 1/12. Adding up all 720 ways to sit on different chairs gives 2.34 %.

So the common coin is three times as good here. With other plans the two chances are much closer. The guess says that the order never turns around.

## Why the plan may be used at most half of the time

For three people there is a plan where both chances are equal for a fair coin. Each person takes one of two neighbouring chairs in a circle of three. If the coin chooses the plan more often than that, one coin each becomes better. So "at most half" is part of the guess.

## What was known

The guess was proved for three people in 1982 and for four people in 2024 and 2026. Two recent texts claim a proof for five. A text by C. Davis from November 2026 says that the guess holds for all sufficiently large groups, but not from which size on.

## What is proved here

**The guess is right for every group of 4,300 people or more, and for groups of 6, 7, 8, 9, 10 and 11 people, whatever the plan is.** In detail:

1. For **every number of people from 4,300 up** and every plan. This is the first proof that we know of with a definite size.
2. For **6, 7, 8, 9, 10 and 11 people** and every plan. For 6 to 10 people we also prove that the two chances are equal only if the plan is itself the random pick.
3. For every number of people from 8 up, for all plans that are **far from the random pick**.
4. For every number of people from 11 up, for all plans that are **close to the random pick**.
5. For **fifteen kinds of plans in between**. Examples: nobody has a strong preference for any chair. Or nobody avoids any chair too much: everyone still gives it at least about half of the chance that it has in the random pick. Or there are at most four different types of people, in a group of 22 or more. Or the group splits almost completely into two separate groups. Or a few chairs are chosen in any way you like, and the choices for the other chairs are spread out. Some of these kinds are proved only for larger groups, for example from 1,000 people up.

We found all of these proofs ourselves, between 22 and 25 December 2026. The results are new: in our searches up to 24 December 2026 we found no earlier proof.

## What remains open?

Groups of 12 up to 4,299 people, for plans that are neither far from the random pick nor close to it and not of one of the fifteen kinds.

## The ideas behind the proofs

**Small groups.** The difference between the two chances is a long expression in the numbers of the plan. If you can write such an expression as a sum of squares, it can never be negative. A computer found such sums of squares. Checking them is much easier than finding them, and it needs only whole numbers and fractions. For 11 people such sums cover the plans in the middle, and the ideas under "Far and close" cover the others.

**Large groups.** Imagine that the chairs are uncovered one after the other, and each time you see who took it. How much you can still be surprised is measured by a number called entropy. A few chairs with the most lopsided choices are uncovered first. For the others the proof looks at all orders in which they can be uncovered, and takes the average. Our estimate for each chair loses a little, and with a large group these losses are small compared with the gain. All losses are tracked with explicit numbers, and this is where 4,300 comes from.

**Far and close.** If the plan is far from the random pick, the chance with the plan alone is so large that the common coin wins. If it is close, the difference of the two chances can be estimated term by term.

## What is it good for?

It is basic research. The number behind the question is called the *permanent* of a table of numbers. For a table of zeros and ones it counts in how many ways things can be matched, for example people with tasks. Permanents are notoriously hard to compute. They also describe the results of experiments with photons in quantum computing. Inequalities like this one say how a permanent behaves without computing it.

## How sure can you be?

The proofs are written texts, together with programs that check the long calculations. You can [run the programs yourself](VERIFY.md). A second AI agent, which had not written the proofs, read every one of them and recomputed the main numbers. The proofs have not been checked in Lean yet, a program that checks every logical step of a proof, and no outside mathematician has reviewed them yet.

[Back to the homepage](README.md) · [Introduction and references](https://github.com/muhuuh/lih-wang-permanent/blob/main/part0_intro.md)
