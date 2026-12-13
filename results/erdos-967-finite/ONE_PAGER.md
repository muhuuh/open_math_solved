# Can a finite set of spinning arrows close up?

**Erdős problem 967 · [Mathematical proof](README.md) · [Lean checks](VERIFY.md)**

Draw an arrow one unit long pointing right. Add three more arrows of lengths $1/2$, $1/3$ and $1/5$. Let the three arrows rotate clockwise, each at a different speed. The speed for the arrow of length $1/n$ is $\log n$ radians per second.

Can the four arrows, placed tip to tail, ever bring you back to the starting point?

There is just enough length. The three rotating arrows together measure $31/30$, a little more than the fixed arrow. If you could choose their angles separately, you could close the loop. But all three angles have to come from **the same clock**.

## The answer is no

The same answer holds for any finite set of distinct integers greater than one. In complex notation the arrow for $n$ at time $t$ is $n^{-1-it}$. We show that

$$
1+\sum_{n\in A} n^{-1-it}\ne 0.
$$

Finiteness matters. [F. Yip](https://arxiv.org/abs/2512.16528) showed that an infinite sequence can close the loop even when the sum of the arrow lengths is finite.

## Why the clock matters

At time zero all the arrows point right. At any other time, [OpenAI's Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15) gives a strong constraint. Among the three rotating arrows, some pair satisfies **no nonzero polynomial equation with rational coefficients**.

Now imagine the four arrows did close up. Once we knew that pair, the last arrow would be forced. Its length is fixed, so the distance from the tip of the first three arrows back to the start would have to equal that length. Squaring the distance and using the lengths of the chosen pair gives exactly the kind of polynomial equation that the theorem rules out. The [short proof](README.md#4-a-separate-proof-for-2-3-and-5) writes it down.

## What about numbers such as 6, 12 and 18?

The arrow for 6 is the product of those for 2 and 3. This shows why we cannot expect all the arrows to be independent. Instead, we work with one variable for each prime factor.

Schanuel's theorem lets us leave out just one prime and keep the remaining variables independent. A closed loop and its mirror image would then give two equations. We eliminate the variable for the omitted prime to obtain one equation in the others.

The delicate point is that elimination can produce a useless equation like $0=0$. We check this by taking the coefficients modulo the omitted prime. Most terms disappear, and the surviving terms have distinct patterns of prime factors. They cannot cancel. The resulting equation really does contradict independence.

## What has Lean checked?

Lean checked both deductions with the stated transcendence bound as an explicit input. The [verification notes](VERIFY.md) distinguish those checks from the separate task of building everything together with OpenAI's Lean library.
