# Toolkit

Things we built while solving the problems in [`results/`](../results/README.md) that others can reuse.

## Methods (`methods/`)

These are techniques, not theorems. The ideas behind them are classical. What we built is a way to make them work
inside Lean at a scale that turned problems we had written off as infeasible into proofs that check in minutes.

| Method | In short | Used in |
|---|---|---|
| Kernel-checked polynomial certificates | Huge polynomial identities and inequalities are packed into big integers (Kronecker substitution) and checked by one kernel evaluation | mo-107534, mo-487033 |
| Parallel splitting by exact Lean statements | A long proof is cut into pieces with exact Lean statements, built and compiled separately, then joined by name | mo-107534, mo-452479, mo-487033 |

## Kits (`kits/`)

These are sets of Lean definitions and lemmas for theories that Mathlib did not cover. We checked them against the
Mathlib version our proofs use (August 2026), not yet against the latest Mathlib.

| Kit | What it gives | Built for |
|---|---|---|
| Circle packings | radii by a variational argument, layout, and non-overlap by crossing counts (on top of a credited planar-map kit by other Left to Solve contributors) | mo-211782 |
| Kasteleyn signings | determinants that count perfect matchings of planar bipartite graphs | mo-317026, reused in mo-273408 |
| Jack polynomials | the Knop–Sahi combinatorial formula and the dual Cauchy identity | mo-474925 |
| Explicit formula for primes | the von Mangoldt explicit formula with full convergence | mo-357739, reused in mo-386777 |
| Circle method for three-term progressions | major/minor arc estimates for p₁ + p₃ = 2p₂ | mo-452479 (built on a credited kit from Left to Solve) |
| Schur functors and straightening | a characteristic-free straightening law and hook-content rank formula | mo-459941, reused in mo-422489 |
| Brunn–Minkowski and Prékopa–Leindler (one-dimensional) | convex-body and log-concave basics | mo-501201, reused in mo-447877 |
| Ehrhart theory | lattice-point counts of lattice polytopes | mo-10885 |

Each kit page will list its main lemmas by name, the file they live in, and how to copy them into another project.
