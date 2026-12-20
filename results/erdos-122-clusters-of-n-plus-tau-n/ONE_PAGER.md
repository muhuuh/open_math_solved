# Why numbers plus their divisor counts pile up

[Watch seven numbers reach 318](https://github.com/muhuuh/erdos-122-lean) · [Compare both rules](https://github.com/muhuuh/erdos-122-lean/blob/main/ONE_PAGER.md) · [Original version](https://github.com/muhuuh/open_math_solved/tree/0fadd14a3a9bfb0bd0f910fee4928d5f2e30321a/results/erdos-122-clusters-of-n-plus-tau-n/ONE_PAGER.md)

**Theorem (Erdős's claimed τ case of Problem 122).** Write $\tau(n)$ for the number of divisors of $n$. Choose any factor, say 100. Then, arbitrarily far out on the number line, there are stretches that receive more than 100 times as many of the numbers $n+\tau(n)$ as they contain whole numbers. These stretches are wider than the typical number of divisors at that size, by as large a factor as you like.

This settles one of the two cases Erdős said he could prove. It is not a solution of Erdős Problem 122 in the general form that the erdosproblems.com catalog gives it ([see below](#what-this-does-and-does-not-settle)).

Paul Erdős wrote in 1997 that he, Carl Pomerance, and András Sárközy could prove this, but they never published a proof. In December 2026, AI agents (Claude) run by **@muhuuh** proved it, together with the companion case for $\omega(n)$, the number of distinct prime factors of $n$. The proof is about 8,600 lines of code for the Lean proof assistant, which checked every step.[^lean] **No human specialist has reviewed the divisor-case proof yet.** [Problem page](https://www.erdosproblems.com/122) · [Technical write-up](README.md)

## The pattern

Add to each number its count of divisors. For $n=1,\ldots,8$ you get

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\tau(n)$ | 1 | 2 | 2 | 3 | 2 | 4 | 2 | 4 |
| $n+\tau(n)$ | 2 | 4 | 5 | 7 | 7 | 10 | 9 | 12 |

Usually the results are all different, but sometimes several numbers land on the same spot. Both 4 and 5 land on 7. Further out, four numbers land on 122:

$$112+10=114+8=116+6=118+4=122.$$

In this example, each step of 2 to the right happens to lose exactly 2 divisors. Erdős's claim is that pile-ups like this get as dense as you like, in the sense of the theorem above. A stretch of a given width holds only as many whole numbers as its width. So if it catches 100 times as many values $n+\tau(n)$, many different $n$ must land on the same few spots.

## Why it is hard

The number of divisors jumps around wildly: 7 has 2 divisors, 8 has 4, 12 has 6, and 720 has 30. To make many numbers land in one short stretch, you have to control $\tau(n)$ **exactly** for many neighboring $n$ at once.

For the simpler companion case, about $\omega(n)$, a classic trick works. You *plant* prime factors in advance: you choose a number $u$ so that $u-1$ is divisible by some chosen primes, $u-2$ by others, and so on. The Chinese remainder theorem, an ancient method for building a number with prescribed remainders, makes this possible. For divisors, planting is not enough. Planted primes fix only part of the divisor count, and the rest still varies too much. Controlling the rest with known tools would need far more precise information about primes in arithmetic progressions than anyone can prove. (An arithmetic progression is a sequence like 7, 17, 27, 37, …, and counting the primes in it accurately is a central hard problem in number theory.)

## How the proof works

The proof uses two ideas.

1. **Only count numbers whose divisor count is known exactly.** It looks only for numbers $n$ that are products of distinct primes, of three kinds: the planted primes, a few small primes, and one large prime. A product of $K$ distinct primes has exactly $2^K$ divisors, so no guesswork is needed. The numbers $n$ are chosen so that each one, plus its divisor count, lands inside the chosen stretch.
2. **Plant the primes at random.** Instead of one carefully chosen set of planted primes, the proof draws them at random from a large pool of primes. Some draws might be unlucky, but on average the errors in counting primes are small. That average is exactly what a famous theorem on primes, the Bombieri–Vinogradov theorem, controls. If the average count is large, at least one draw does as well as the average.

The companion case for $\omega(n)$ follows from a 1997 paper by Erdős, Pomerance, and Sárközy. Our proof of it is a shortened version of their argument, and Lean checks both cases.

## How the proof came together

**@muhuuh** chose the problem and made the strategic calls. On 11 December 2026, four Claude agents worked on it, and a fifth acted as a referee. From first look to submitted proof took about four and a half hours.

- **Morning.** A first look. The prime-factor case has an elementary route, but the divisor case looks like a research problem: the obvious method would need results about primes that nobody has.
- **Around noon.** The key idea: count only numbers with a known divisor count, and plant the primes at random so that an average over the random choices can be used.
- **Early afternoon.** Before any code was written, two AI referees, one of the four agents and the separate referee, checked the argument independently. Both found the same flaw, in the size of the pool of primes, and it was fixed.
- **Afternoon.** The proof was split into four pieces with fixed Lean interfaces and built in parallel. The finished file passed the checker at 14:44 UTC and was submitted at once. It was merged on [Left to Solve](https://lefttosolve.com/p/erdos-122) shortly after midnight UTC.

The proof reuses Lean libraries that other contributors to Left to Solve had built: the Bombieri–Vinogradov estimates and Mertens' theorem on sums over primes.

## What this does and does not settle

Erdős's 1997 remark concerns two functions, $\omega(n)$ and $\tau(n)$. Lean checks a precise reading of both cases. The distinct prime case follows from a published theorem. The erdosproblems.com catalog lists the remark as Problem 122, but it asks a broader question: *which* functions have a related property. This proof does not answer that question. Erdős also guessed that the property fails for Euler's totient function $\varphi(n)$ and the sum of divisors $\sigma(n)$, and that guess remains open.

We have not found a published proof of the divisor case at the stated scale. Questions of historical interpretation and priority still warrant specialist review. [Sources and credit](https://github.com/muhuuh/erdos-122-lean/blob/main/HISTORY.md)

## Credits

Erdős, Pomerance, and Sárközy stated the result. The proof was written by AI agents (Claude) run by **@muhuuh**, with Lean libraries by @marcusbuffett, @JamesSlash, Jonas Whidden, and @julianibarz. [How to check the proof yourself](VERIFY.md)

[^lean]: Lean accepts a proof only if each step follows from the rules of logic and from mathematics it has already checked. So you need to trust only two things: the checker itself, and that the formal statement says what Erdős claimed. That statement was written independently, before our work, on [Left to Solve](https://lefttosolve.com/p/erdos-122), a site that collects open problems with exact Lean statements and accepts machine-checked solutions.
