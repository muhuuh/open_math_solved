# How to check the proof of the Nikolov–Rafailov conjecture

[Result](README.md) · [One-pager](ONE_PAGER.md) · [Dedicated edition](https://github.com/muhuuh/nikolov-rafailov-lean)

## Choose a check

| Goal | Start here |
|---|---|
| Read the statements that Lean checked | [The conjecture](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/Circle.lean#L166) · [The system of equations](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/lean/System.lean#L81) |
| See the automatic check | [Latest runs on GitHub](https://github.com/muhuuh/nikolov-rafailov-lean/actions/workflows/lean.yml) |
| Read the recorded results | [Run on a laptop](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/verification/lean.txt) · [The checks of December, file by file](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/SOURCES.md) |
| Confirm that the files are the originals | [Compare the files](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/VERIFY.md#compare-the-files-with-the-originals) |
| Repeat the Lean check | [Instructions below](#repeat-the-lean-check) |

## Repeat the Lean check

The Lean files are in the dedicated edition. You need Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later, about 10 GB of disk space and 16 GB of memory. A full run takes many hours on a laptop.

```sh
git clone --config core.autocrlf=false https://github.com/muhuuh/nikolov-rafailov-lean.git
cd nikolov-rafailov-lean
elan toolchain install leanprover/lean4:v4.33.1
git clone --config core.autocrlf=false --branch v4.33.1 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib-nr
(cd ../mathlib-nr && lake exe cache get)
python3 verify.py ../mathlib-nr
```

The script compares every Lean file with its recorded checksum and compiles all of them. It checks that the theorem on the equations has exactly the type of the original statement, and it reads which axioms the final theorems use. The allowed ones are `propext`, `Classical.choice` and `Quot.sound`. [What the script does](https://github.com/muhuuh/nikolov-rafailov-lean/blob/main/VERIFY.md#run-lean)

## Pinned versions

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`) |
| Original files on Left to Solve | [commit `d1b39b16f2d492afb397865e6860fd41f756d8ab`](https://github.com/lefttosolve2/open-math-agents/tree/d1b39b16f2d492afb397865e6860fd41f756d8ab) |

## Not checked by Lean

The numbers in the examples and the explanations on these pages. No mathematician has reviewed the pages yet.
