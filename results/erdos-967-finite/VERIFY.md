# Checking the finite Erdős–Ingham deductions

[Mathematical argument](README.md) · [Short account](ONE_PAGER.md) · [Attribution](NOTICE)

## Scope of the checks

| Source | What it establishes | Local status |
|---|---|---|
| [Statement.lean](lean/Statement.lean) | The two propositions, adapted from [Formal Conjectures, lines 71–86](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/967.lean#L71-L86) | Definitions only |
| [Proof.lean](lean/Proof.lean#L617) | `Arith967.all_sums` deduces the general result from Schanuel's inequality in arbitrary dimension | Passed Lean 4.33.1 |
| [ThreePrimes967.lean](lean/ThreePrimes967.lean#L433) | `Rank967.three_primes` deduces the three-prime result from the inequality in dimension six | Passed Lean 4.33.1 |
| [FiniteFromOpenAI.lean](lean/FiniteFromOpenAI.lean) and [ThreeFromOpenAI.lean](lean/ThreeFromOpenAI.lean) | Supply the external theorem by name in the OpenAI project | Integration files, untested with Lean 4.34.1 |

In both checked theorems, `lower` is a **parameter**. It has the type of the [published theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15) or its specialization at six. The definitions of `term` in the proof files unfold to the same expression as `summand` in the statement file. Neither proof declares an axiom or uses a proof placeholder.

The axiom report concerns the two implications. It does not certify the external input. These are independent publications with no claim of Left to Solve acceptance for either full result.

## Reproduce the two local deductions

With [elan](https://github.com/leanprover/elan) installed, start at the root of this repository. The local checks used Lean 4.33.1 and Mathlib at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin those versions for a standalone checkout.

```sh
cd results/erdos-967-finite
lake update
lake exe cache get
lake env lean lean/Statement.lean
lake env lean lean/Proof.lean
lake env lean lean/ThreePrimes967.lean
```

Check the proof files separately. They share some helper declaration names. Each is self-contained over Mathlib. The original runs used the pinned Formal Conjectures project's Mathlib cache, with two Lean threads. The commands above describe a fresh setup.

Expected final output from each proof file, respectively, includes

```text
'Arith967.all_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rank967.three_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These SHA-256 digests identify the exact proof files checked locally. On a system with GNU Coreutils, use `sha256sum lean/Proof.lean lean/ThreePrimes967.lean`.

```text
106bf628e1dd9c1b3db79ea4964243e9d1df09b641c0937102921a2620f2c899  lean/Proof.lean
6466e823ca5c05f2b0ec5b08316262cb7501a5d809db9428ca8d1e7cb215d9ab  lean/ThreePrimes967.lean
```

## Optional integration with OpenAI's library

The [OpenAI revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) uses Lean 4.34.1. The files below apply `OAI.NumberTheory.Transcendence.schanuel` from the actual library. Its [proof module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L736-L740) is a separate dependency.

The following is a proposed integration test for an existing checkout of that revision. It has **not** been run end to end. Building the external dependency can be substantial. The local files may need changes for the newer Mathlib version. Run this from the result folder, replacing the path to the checkout.

```sh
set -eu
work=$(mktemp -d)
cp lean/Proof.lean lean/ThreePrimes967.lean lean/*FromOpenAI.lean "$work/"
cd /path/to/openai-math/lean
test "$(git rev-parse HEAD)" = 0a7d702ba75db81ba09de7600adeefcd637588c1
lake build OAI.NumberTheory.Transcendence.Schanuel
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -R "$work" -o "$work/Proof.olean" "$work/Proof.lean"
lake env lean -R "$work" "$work/FiniteFromOpenAI.lean"
lake env lean -R "$work" -o "$work/ThreePrimes967.olean" "$work/ThreePrimes967.lean"
lake env lean -R "$work" "$work/ThreeFromOpenAI.lean"
```

For a complete check, inspect the final axiom reports for `ErdosIngham967.finite` and `ErdosIngham967.two_three_five` as well as the exit status. Only the standard axioms above are expected.
