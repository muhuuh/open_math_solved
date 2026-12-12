# Results

One folder per result, named `<id>-<short-name>`, for example `mo-107534-log-convexity-of-power-sum-ratios`.
Each folder is written and reviewed on its own before it is added here. The overview table in the
[main README](../README.md) lists every planned result.

## What every result folder contains

```
<id>-<short-name>/
├── README.md       for mathematicians
├── ONE_PAGER.md    for a general audience
├── VERIFY.md       how to reproduce the Lean check
├── figures/        optional: figures, with the script that draws them
└── lean/
    ├── Statement.lean   the formal statement from Left to Solve
    └── Proof.lean       our proof, byte-identical to the merged upstream file
```

**README.md** covers, in this order (see [mo-107534](mo-107534-log-convexity-of-power-sum-ratios/) for the first
example):

1. **Title, lead and facts**: the result in one paragraph; tag (A–E), dates, file size, build time, axioms, the
   SHA-256 hash matching the upstream file, and what is checked by Lean versus argued on paper.
2. **Statement**: the question in words and the exact Lean statement.
3. **What is new**: what was known before, and what this proof adds.
4. **The proof**: a short outline, then the main steps with their key lemmas named and linked into the Lean file,
   and where the difficulty lies.
5. **Scope, consequences and open questions**: how the result relates to the original question or conjecture,
   what follows from it, and what remains open.
6. **Reusable pieces and layout**: lemmas and kits others can reuse (see [`toolkit/`](../toolkit/)), and a map of
   the Lean file.
7. **How the proof was found**: a dated chronicle of the main steps and the routes set aside.
8. **Prior work, verification and credits**: earlier and related work, how to reproduce the check, the original
   question, the Left to Solve page, the merged pull request, and credits.

**ONE_PAGER.md** is about one page for a general reader: the question, why anyone cares, what was done
and how in everyday words, and what it means.

## Published so far

- [mo-107534 · Ratios of consecutive power sums are log-convex](mo-107534-log-convexity-of-power-sum-ratios/) (van de Lune–te Riele conjecture, 2005)
- [erdos-122 · Erdős's claimed τ case of Problem 122: the values n + τ(n) cluster](erdos-122-clusters-of-n-plus-tau-n/) (Erdős, 1997)
