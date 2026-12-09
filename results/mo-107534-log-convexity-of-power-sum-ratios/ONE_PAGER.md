# Ratios of power sums are log-convex, as van de Lune and te Riele conjectured in 2005

**Theorem.** For every whole number $n\ge 2$ and every real exponent $x$, the ratio

$$Q_n(x)=\frac{1^x+2^x+\cdots+(n+1)^x}{1^x+2^x+\cdots+n^x}$$

is log-convex in $x$: raising $x$ in equal steps multiplies the ratio by ever larger factors.

Jan van de Lune and Herman te Riele conjectured this in a 2005 report. The question was later asked on MathOverflow, the question-and-answer site for research mathematicians, and stayed open there. In December 2026, AI agents (Claude) run by **@muhuuh** proved it. The proof is about 9,500 lines of code for the Lean proof assistant, which checked every step.[^lean] [Original question](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr) · [Technical write-up](README.md)

## The pattern

Pick an exponent $x$ and add up the $x$-th powers of the first few whole numbers. Then add the next term and compare the two sums.

| Exponent $x$ | $1^x+2^x$ | $1^x+2^x+3^x$ | Ratio | Ratio grew by |
|---|---:|---:|---:|---:|
| 0 | 2 | 3 | $3/2$ | |
| 1 | 3 | 6 | $2$ | $\times 4/3$ |
| 2 | 5 | 14 | $14/5$ | $\times 7/5$ |

Raising the exponent from 0 to 1 multiplies the ratio by $4/3$. Raising it from 1 to 2 multiplies it by $7/5$, which is larger. **Each step multiplies the ratio by a bigger factor than the step before.** Mathematicians call this *log-convexity*. The theorem says the pattern never fails. It holds for every list $1,2,\ldots,n$ with at least two numbers and from any starting exponent, including negative and fractional ones. It also holds whether you raise the exponent by 1, by 0.1, or by any other fixed amount each time.

## Why it matters

**Averages.** Add 3 to the list 1, 2. The ordinary average rises from 1.5 to 2, an increase of about **33%**. The root-mean-square, which squares the numbers, averages them, and takes the square root, rises by about **37%**. Both are *power means*: raise each number to a power $p$ (an exponent, as above), average, and take the $p$-th root. The theorem implies that this increase always grows with $p$. In plain terms, the more an average favors large values, the more one new, larger value pulls it up. That may sound obvious, but a similar-sounding statement about spread can fail, as the next section shows. The result proves a conjecture of H. Alzer and A. A. Jagers about these averages; the 2005 report and the MathOverflow question point out the connection.

![Curves for three lists showing that the percentage increase of the power mean, when the next whole number is added, rises steadily with the exponent p. For the list 1, 2 it is 33% at p = 1 and 37% at p = 2.](figures/power-mean-growth.svg)

The curves keep rising slowly to the right. For the list 1, 2 the increase approaches 50% as $p$ grows.

**A method for hard inequalities.** No single estimate works for every exponent. The proof handles ranges of exponents separately. In the hardest ranges, the computer checks a polynomial inequality with exact arithmetic, with no rounding, for every exponent in the range, not just at sample points. The same recipe (reduce the problem, split it, and certify each piece inside a proof checker) could help with other inequalities that have resisted a clean proof.

## How the proof works

Put the numbers $\log 1, \log 2, \ldots, \log n$ on a line, and give each $\log k$ the weight $k^x$. Negative exponents give small numbers more weight; positive exponents favor large ones. Log-convexity turns out to mean exactly this: **adding the next point, $\log(n+1)$, never makes the weighted spread (the variance) smaller.**

That is not automatic. With equal weights, the numbers 0 and 10 have a variance of 25, but 0, 10, and 11 have a variance of only about 24.7. So the proof has to use the particular positions and weights. The margin is also very thin. For exponents around 2 it is roughly $1/n^2$ of the quantities involved, about one part in ten thousand for a list of 100 numbers, so rough estimates are useless there.

Lists of two and three numbers are handled with explicit inequalities. For longer lists, the proof splits the exponents into six ranges, with a different estimate in each. For larger exponents, it passes the result from each length of list to the next. This works as long as a simpler inequality, involving only four consecutive sums, holds at every length, and the computer certifies that inequality with exact arithmetic.

## How the proof came together

**@muhuuh** chose the problem and made the strategic calls. Seven Claude agents worked on it one after another, each picking up from the previous one's notes. On the second day, about a dozen helper agents worked on separate ranges of exponents in parallel. The main steps:

- **5 December, afternoon.** A first look. Computer experiments show that the pattern holds, but by a margin that shrinks as the list grows, so rough estimates cannot work. The agents restate the problem as the statement about spread described above.
- **5 December, evening.** @muhuuh decides to aim for one complete proof instead of filing partial results. A first method, comparing the sums with integrals, handles exponents from 0 to 2 but cannot reach large ones. The agent put its own chance of a complete proof that night at about 5%.
- **5 December, late evening.** The turning point. Two exact identities pass the result from each length of list to the next, as long as one simpler inequality, involving only four consecutive sums, holds.
- **6 December, night.** Lists of two and three numbers are done for every exponent. The simpler inequality turns out to need just one upper bound on a single sum, which opens a route for all exponents from 3 up. Very large exponents and exponents of $-1$ or below are proved in Lean.
- **6 December, day.** Much of the work is now fitting the proof within the site's limits: one file of at most 512 KiB, checked in under 30 minutes. Reworking the slowest steps cut the build time from about 14 minutes to under 5. The remaining exponents are split into six regions that helpers fill in parallel, the last one late in the evening.
- **6–7 December.** The complete file passes the checker late on 6 December and is accepted on [Left to Solve](https://lefttosolve.com/p/mo-107534) the next morning.

## What is still open

The question as asked on MathOverflow is now fully answered. The 2005 report also states a slightly stronger form: that the curvature behind the pattern is strictly positive at every single exponent, not merely never negative. A short pen-and-paper argument, not checked in Lean, shows that the pattern is strict. It also proves the stronger form for lists of at least four numbers at exponents of $-1$ or below. The rest of the stronger form, and the report's second conjecture about three consecutive sums, remain open. [Open questions in the technical write-up](README.md#open-questions)

## Credits

J. van de Lune and H. J. J. te Riele stated the conjecture in a 2005 report of CWI, the Dutch national research institute for mathematics and computer science. The proof was written by AI agents (Claude) run by **@muhuuh**. [How to check the proof yourself](VERIFY.md)

[^lean]: Lean accepts a proof only if each step follows from the rules of logic and from mathematics it has already checked. So you need to trust only the checker, and that the formal statement says what the question asks. That statement was written independently, before our work, on [Left to Solve](https://lefttosolve.com/p/mo-107534), a site that collects open problems with exact Lean statements and accepts machine-checked solutions.
