# How to check the results on angles between lines

[Result](README.md) · [One-pager](ONE_PAGER.md) · [Dedicated edition](https://github.com/muhuuh/fejes-toth-angle-sums)

## Choose a check

| Goal | Start here |
|---|---|
| Inspect the statements that Lean checked | [Result 4](lean/Theorem4.lean#L61) · [Result 5](lean/Statement.lean#L63) · [all fifteen](lean/README.md#what-is-proved) |
| Repeat the Lean check (results 4 and 5) | [Instructions below](#repeat-the-lean-check) |
| Repeat the computer parts of results 1 and 3 | [Programs and instructions in the dedicated edition](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/VERIFY.md) |
| Read the recorded results | [Lean](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/verification/lean.txt) · [programs](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/verification/programs.txt) |

## Repeat the Lean check

You need Git, [elan](https://github.com/leanprover/elan), Python 3 and enough disk space for Mathlib. Start in this folder.

```sh
cd lean
lake exe cache get
python verify.py
```

The script builds all files with Lean 4.33.1 and Mathlib v4.33.1, checks that every theorem has exactly the type of the statement with its name, checks the axioms and lets `leanchecker` check the compiled files again.

## Files

| File | SHA-256 |
|---|---|
| [`Statement.lean`](lean/Statement.lean) | `7e67ca6ed3502bdf499932af2b57f7bdfb7bc157dc0dd4b798f71b1380131b9e` |
| [`Final.lean`](lean/Final.lean) | `46413cabdfead54a4540c75161ea8cfcdeb2061c5f866c979ce410a390e239e8` |
| [`Theorem4.lean`](lean/Theorem4.lean) | `24026c64c100416c17489addbff13651fbefc7e5acc83af4706fe6a098275105` |

The files are identical to those in the dedicated edition.

## Not checked by Lean

Results 1, 2 and 3, the case of at most $2d$ lines, and the explanations on these pages. No mathematician has reviewed the work yet.
