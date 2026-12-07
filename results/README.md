# Results

One folder per result, named `<id>-<short-name>`, for example `mo-107534-log-convexity-of-power-sum-ratios`.
Each folder is written and reviewed on its own before it is added here. The overview table in the
[main README](../README.md) lists every planned result.

## What every result folder contains

```
<id>-<short-name>/
├── README.md       for mathematicians
├── ONE_PAGER.md    for a general audience
└── lean/
    ├── Statement.lean   the formal statement from Left to Solve
    └── Proof.lean       our proof, byte-identical to the merged upstream file
```

**README.md** has the same sections in every folder:

1. **The problem**: the question in words, and the exact Lean statement.
2. **Background**: where the question comes from, who asked it, and what was known before.
3. **Why it matters**: what the result is used for, and what it connects to.
4. **How it was solved, in plain language**: the idea of the proof without formulas.
5. **How it was solved, the Lean method**: a technical summary for mathematicians, covering the proof's
   structure, its key lemmas (by name, so they can be found in the file) and what was built from scratch.
6. **What it unlocks**: consequences, follow-up questions, and the kits from [`toolkit/`](../toolkit/) that it
   created or used.
7. **Facts**: tag (A–E), date, file size, compile time, axioms, and the SHA-256 hash matching the upstream file.
8. **Links and credits**: the original question, the Left to Solve page, the merged pull request, the statement's
   author, and the literature.

**ONE_PAGER.md** is about one page for a general reader: the question, why anyone cares, what was done
and how in everyday words, and what it means.

## Published so far

None yet. The first one in preparation is mo-107534.
