# Lean proofs of Theorems 4 and 5 and their corollaries

Results 4 and 5 of the overview are proved in Lean 4 with Mathlib. The text of the proofs is [part 4](https://github.com/muhuuh/fejes-toth-angle-sums/blob/main/part4_near_best_sets.md): sections 4.1 to 4.6 for Theorem 4 and section 4.8 for Theorem 5. The other results of the paper are not formalized.

| file | content |
|---|---|
| `Theorem4.lean` | Theorem 4 and Corollaries 4.1 and 4.2, one file that needs only Mathlib. The first 100 lines contain only definitions and statements. This is what a reader has to compare with the text |
| `Statement.lean` | definitions and statements for Theorem 5 and its corollaries, about 140 lines. The definitions are the same as in `Theorem4.lean` |
| `Final.lean` | Theorem 5 and its corollaries, one file that needs only Mathlib. It begins with the same definitions and statements, word for word, and then proves them |
| `Sanity.lean`, `Sanity4.lean` | a few concrete values and one use of each theorem with concrete numbers |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | versions: Lean 4.33.1, Mathlib v4.33.1 |
| `verify.py` | builds everything and checks types, axioms and kernel replay |

## What is proved

A line is given by a unit vector of `EuclideanSpace ℝ (Fin d)`. `angleSum v` is the sum of the angles over all pairs of the list `v`, in radians. `maxAngleSum d N` is the value of the balanced repeated basis. The conclusion of every statement below is `angleSum v ≤ maxAngleSum d N`, for every number `N` of lines.

| statement | theorem | in the text |
|---|---|---|
| `BasesOfPartsAndFurtherLines` | `Proofs.basesOfPartsAndFurtherLines` | Theorem 4 of part 4 |
| `AddBases` | `Proofs.addBases` | Corollary 4.1 |
| `BasesAndFewLines` | `Proofs.basesAndFewLines` | example after Corollary 4.1: any orthonormal bases and at most `d` arbitrary lines |
| `MultipleAxesAndFurtherLines` | `Proofs.multipleAxesAndFurtherLines` | Corollary 4.2, also with all further lines equal |
| `PlanesLinesAndFurtherLines` | `Proofs.planesLinesAndFurtherLines` | Remark 1 after Corollary 4.2 |
| `Theorem5` | `Proofs.theorem5` | Theorem 5 of part 4 |
| `CoordinatePlanes` | `Proofs.coordinatePlanes` | Corollary 4.3 (also found and first published by B. Stone) |
| `NonnegativeCoordinates` | `Proofs.nonnegativeCoordinates` | Corollary 4.4 |
| `OrthogonalParts` | `Proofs.orthogonalParts` | Corollary 4.5, also for parts of any dimension in which the conjecture holds |
| `OneCommonPart` | `Proofs.oneCommonPart` | Corollary 4.5, last sentence |
| `PlanesAndOneLine` | `Proofs.planesAndOneLine` | Corollary 4.6 |
| `Blocks` | `Proofs.blocksTheorem` | Corollary 4.7 |
| `ProductCone` | `Proofs.productCone` | Corollary 4.8, only the case of ℝ⁴ |
| `AroundAnAxis` | `Proofs.aroundAnAxis` | Corollary 4.9. The conjecture in dimension 3 is a hypothesis of the Lean statement. The proof of Chen, Hu and Xu is not included |

`Proofs.boundIsAttained` shows that the balanced repeated basis has exactly the angle sum `maxAngleSum d N`, so the bounds are sharp.

There is no `sorry` and no `native_decide`. The two files print the axioms of all fifteen theorems. They are the three standard ones: `propext`, `Classical.choice`, `Quot.sound`.

## How to check

```
cd lean
lake exe cache get
lake build
```

`Final.lean` and `Theorem4.lean` take about 100 seconds each once Mathlib is there. `python verify.py` builds the files too, and then checks the type and the axioms of every theorem and replays the compiled files in the kernel. We compiled the files with Lean 4.33.1 and Mathlib v4.33.1 on Windows 11. [GitHub](https://github.com/muhuuh/fejes-toth-angle-sums/actions/workflows/lean.yml) runs `verify.py` on Linux.

## Differences between the Lean proof and the text

- Theorem 4: the text gives every further line a random label. In Lean the labels of the projections of the further lines are random too, but then each further line takes the label that costs least. This is at most the average in the text.
- The case d = 0 is treated separately.
- The known bound for lines in coordinate planes is proved with one random number for each pair of axes. The text does the same in section 4.1, with a picture of crosses.
- In the replacement step two entries of the list that are the same line need no condition on their components.

## Not in Lean

Theorems 1 to 3, Remarks 2 and 3 of section 4.6, Corollary 4.8 for products of more than two vectors, and all statements about equality.
