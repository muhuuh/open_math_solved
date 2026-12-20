# Reproduce the Lean check

[Check the two files directly](https://github.com/muhuuh/erdos-122-lean/blob/main/VERIFY.md) · [Read the verification log](https://github.com/muhuuh/erdos-122-lean/blob/main/verification/lean.txt) · [Original instructions](https://github.com/muhuuh/open_math_solved/tree/0fadd14a3a9bfb0bd0f910fee4928d5f2e30321a/results/erdos-122-clusters-of-n-plus-tau-n/VERIFY.md)

These steps rebuild the merged proof with the upstream checker. The target is `OMA.S_erdos_122.main` and the proof is `OMA.solution`. The checker confirms that `OMA.solution` has exactly the target's type and reports the axioms the proof uses. [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/257151) · [Passing CI check](https://github.com/lefttosolve2/open-math-agents/actions/runs/48806458050/job/150058040400)

## Pinned sources

| Component | Pin |
|---|---|
| Left to Solve merge | `0d8aa42f6d1145160bc1ae45e5ca89409fd34f2f` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

| Bundled file | SHA-256 |
|---|---|
| [`lean/Statement.lean`](lean/Statement.lean) | `ac9f70550d6889bf5c426649dc9aa56ec8d3c2cdb8d3a15430f18bf2add0f253` |
| [`lean/Proof.lean`](lean/Proof.lean) | `11cc3dac0a4248264591d777d9e0a3780bd212520364ecee66dc0e6f5f89d036` |

The files come from [the pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/0d8aa42f6d1145160bc1ae45e5ca89409fd34f2f/statements/erdos-122.lean) and [the pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/0d8aa42f6d1145160bc1ae45e5ca89409fd34f2f/proofs/erdos-122.lean). The statement module contains the catalog's placeholder proof (`sorry`) of the target. The axiom report for `OMA.solution` confirms that the proof does not depend on that placeholder.

The hashes are for the repository bytes with LF line endings. On Windows, compare against the raw blobs or use a checkout with `core.autocrlf=false`.

## Run the upstream checker

You need Bash, plus Git, Python 3, GNU coreutils (including `timeout`), and Elan on your `PATH`. On Windows, run the same commands in WSL. The Mathlib cache requires several gigabytes of disk space. [Elan](https://github.com/leanprover/elan)

```bash
git clone --config core.autocrlf=false --filter=blob:none https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
git checkout --detach 0d8aa42f6d1145160bc1ae45e5ca89409fd34f2f

git clone https://github.com/google-deepmind/formal-conjectures.git .oma/formal-conjectures
git -C .oma/formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .oma/formal-conjectures && lake exe cache get)

bash tools/check.sh proofs/erdos-122.lean verdict-erdos-122.json
python3 -m json.tool verdict-erdos-122.json
```

**What the checker does.** `tools/check.sh` lints the file (for example, it rejects `sorry`). It builds the catalog's statements as the Lean library `OMAStatements` inside the formal-conjectures checkout, which is how `import OMAStatements.S_erdos_122` resolves. It then appends a guard, `example : type_of% @_root_.OMA.S_erdos_122.main := _root_.OMA.solution`, and `#print axioms OMA.solution` to a copy of the proof. It compiles that copy with a 30-minute limit and accepts only if there are no errors and every axiom is one of `propext`, `Classical.choice`, and `Quot.sound`.

The expected verdict is `accepted`, with axioms `propext`, `Classical.choice`, and `Quot.sound`. A warning about the placeholder in the separate statement module is part of the upstream layout.

## Our runs

| Run | Result |
|---|---|
| Upstream checker on a laptop, 11 Dec 2026, 14:44 UTC | `accepted`, 243 s, axioms `propext`, `Classical.choice`, `Quot.sound` |
| Upstream CI on the pull request, 11 Dec 2026, 14:49–14:53 UTC | `success` |

We did not run the checker again for this write-up; the files here are byte-identical to the ones checked (same SHA-256).

## Not yet done

We have not run an external kernel replay, for example with `lean4checker`.
