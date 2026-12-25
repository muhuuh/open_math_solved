# Can three spinning arrows cancel a fixed one?

**They can come close, but they never close it exactly.** The same is true for every finite set of arrows that follows the rule below. This is the finite part of [Erdős problem 967](https://www.erdosproblems.com/967).

[Mathematical proof](README.md) · [Lean verification](VERIFY.md) · [Record of both checks](replay/checked.txt#L57-L63)

## A near miss

Draw an arrow one unit long pointing right. Keep it fixed. Add three more arrows of lengths $1/2$, $1/3$ and $1/5$. At time zero they all point right. Then each moving arrow turns clockwise at its own speed. The arrow of length $1/n$ turns through $\log n$ radians per second, where $\log$ is the natural logarithm.

Place the arrows tip to tail. Could the last one ever bring you back to the start?

![At 13.87 seconds a unit arrow points right. The arrows of lengths one fifth, one half and one third point back, leaving a gap of about 0.0241 units.](figures/arrows.svg)

*At 13.87 seconds the gap is about 2.4% of the fixed arrow’s length. We added the arrows in the order 1, 5, 2, 3 to make the gap easy to see. Their order does not change the endpoint. [Recreate the figure](figures/arrows.py).*

There is enough length to close the loop. The three rotating arrows together measure $31/30$, a little more than the fixed arrow. If you could choose their angles separately, you could make them cancel it. The catch is that all three angles have to come from **the same clock**.

## Why a near miss leaves the question open

Even a tiny gap leaves two possibilities. The arrows might meet at a time we failed to test, or they might always miss. To rule out an exact meeting, we need an argument that covers every real time, including the moments between any two measurements.

Mathematicians represent each arrow by a complex number, which records its horizontal and vertical displacement. The moving arrow for $n$ is $n^{-1-it}$. Adding the arrows gives the position of the endpoint. A closed loop would make this sum, including the fixed arrow, exactly zero.

## What makes the proof work

At time zero all the arrows point right. At any other time, [OpenAI’s proof of Schanuel’s theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15) lets us pick two of the three moving arrows with a special property. Their complex numbers satisfy no nonzero polynomial equation with rational coefficients. For instance, an equation like $x^2+3xy=1$ would be impossible for that pair.

Now draw the fixed arrow and those two arrows first. If the loop closed, the remaining arrow would have to cover the distance back to the start. We know its exact length. Squaring that distance and using the lengths of the chosen arrows gives a polynomial equation for the pair. That is precisely what the theorem rules out. The [short proof](README.md#4-a-separate-proof-for-2-3-and-5) writes down the equation.

## What changes with more arrows?

We can take **any finite set of distinct integers greater than one**. There is a complication with numbers such as $2,3,6$. Multiplying the complex numbers for 2 and 3 gives the number for 6, so there is already an equation between the arrows.

Our solution is to work with the prime factors. Schanuel’s theorem lets us set aside one prime and keep the remaining prime variables independent. A closed loop and its mirror image would then give two equations. We combine them to remove the variable for the prime we set aside.

The danger is that this might just give $0=0$. We show the equation still has content by taking remainders after dividing its coefficients by that same prime. [A worked example with 2, 3, 4 and 12](README.md#worked-example-with-repeated-prime-factors) shows how the calculation works.

## What this settles

Every **finite** choice obeying the rule leaves a gap at every time. This is the first published complete proof of that fact that we know of. The theorem does not say how small the gap can get. With infinitely many arrows, something different happens. [Fredy Yip](https://arxiv.org/abs/2512.16528) showed that an infinite sequence can close the loop even when the sum of all the lengths is finite.

## How we checked it

On 12 December 2026 we worked out the three-arrow argument and then the proof for arbitrary finite sets. On 13 December, Lean 4.34.1 checked both results end to end using the proof of Schanuel’s theorem from [Andrew Sutherland’s MIT export](https://math.mit.edu/~drew/schanuel/). Lean is a proof assistant that checks each logical step. The drawing is an illustration. The proof covers all real times.

Prepared with OpenAI Codex for [@muhuuh](https://github.com/muhuuh). The [technical account](README.md#prior-work-verification-and-credits) credits the earlier arguments and the contributors whose work we used.
