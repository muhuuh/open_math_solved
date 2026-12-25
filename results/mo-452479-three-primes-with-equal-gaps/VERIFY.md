# How to check the proof on three primes in arithmetic progression

[Result](README.md) · [One-pager](ONE_PAGER.md) · [Dedicated edition](https://github.com/muhuuh/prime-progressions-lean)

## Choose a check

| Goal | Start here |
|---|---|
| Read the statement that Lean checked | [The theorem with all definitions](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/OMAStatements/S_mo_452479.lean#L43) |
| See the automatic check | [Latest runs on GitHub](https://github.com/muhuuh/prime-progressions-lean/actions/workflows/lean.yml) |
| Read the recorded results | [Run on a laptop](https://github.com/muhuuh/prime-progressions-lean/blob/main/verification/lean.txt) |
| Repeat the Lean check | [Instructions below](#repeat-the-lean-check) |
| Repeat the numbers | [Exact sums](https://github.com/muhuuh/prime-progressions-lean/blob/main/VERIFY.md#repeat-the-numbers) |

## Repeat the Lean check

The Lean files are in the dedicated edition. You need Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later, about 10 GB of disk space and 8 GB of memory. The check of the proof takes a few minutes. The download of Mathlib takes longer.

```sh
git clone --config core.autocrlf=false https://github.com/muhuuh/prime-progressions-lean.git
cd prime-progressions-lean
elan toolchain install leanprover/lean4:v4.33.1
git clone --config core.autocrlf=false --branch v4.33.1 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib-pp
(cd ../mathlib-pp && lake exe cache get)
python3 verify.py ../mathlib-pp
```

The script compares both files with the checksums below and compiles them. It checks that the theorem has exactly the type of the original statement, and it reads which axioms the proof uses. The allowed ones are `propext`, `Classical.choice` and `Quot.sound`. With the option `--replay`, Lean's kernel checks the compiled proof file again.

## Files

| File | Original of 7 December 2026 | SHA-256 |
|---|---|---|
| [`PrimeProgressions.lean`](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/PrimeProgressions.lean) | [`proofs/mo-452479.lean`](https://github.com/lefttosolve2/open-math-agents/blob/0307313516f13f6dd2007497272f72b2b9ac98ea/proofs/mo-452479.lean) | `4e33f053ac7f264040f0de6c6d0e584885799e0168cf8f4f7c7da89d10014b86` |
| [`S_mo_452479.lean`](https://github.com/muhuuh/prime-progressions-lean/blob/main/lean/OMAStatements/S_mo_452479.lean) | [`statements/mo-452479.lean`](https://github.com/lefttosolve2/open-math-agents/blob/0307313516f13f6dd2007497272f72b2b9ac98ea/statements/mo-452479.lean) | `6211e380181c04a33816b979d72213ec38585072be844df38b5447ac0af3770b` |

Both files are identical to the originals.

## Not checked by Lean

The totals for single values of X, the decimal digits of the constant, and the explanations on these pages. No mathematician has reviewed the pages yet.
