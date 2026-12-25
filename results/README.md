# Results

One folder per result, named `<id>-<short-name>`, for example `mo-107534-log-convexity-of-power-sum-ratios`.
Each folder is written and reviewed on its own before it is added here. The overview table in the
[main README](../README.md) lists every planned result.

## Folder layout

```
<id>-<short-name>/
├── README.md       for mathematicians
├── ONE_PAGER.md    for a general audience
├── VERIFY.md       how to reproduce the Lean check
├── figures/        optional: figures, with the script that draws them
└── lean/
    ├── Statement.lean   the formal statement
    └── Proof.lean       our Lean proof or deduction
```

For the Left to Solve collection, `Proof.lean` is byte-identical to the merged file. Some results keep their
Lean files only in their dedicated repository, and `VERIFY.md` links to them. Independent
publications identify any external input and document the scope of each check in `VERIFY.md`.
A result can include additional Lean files for separate arguments.

**README.md** covers, in this order (see [mo-107534](mo-107534-log-convexity-of-power-sum-ratios/README.md) for the first
example):

1. **Title, lead and facts**: the result in one paragraph; tag (A–E), dates, file size, build time, axioms, the
   SHA-256 hash matching the upstream file, and what is checked by Lean versus argued on paper.
2. **Statement**: the question in words and the exact Lean statement.
3. **What is new**: what was known before, and what this proof adds.
4. **The proof**: a short outline, then the main steps with their key lemmas named and linked into the Lean file,
   and where the difficulty lies.
5. **Scope, consequences and open questions**: how the result relates to the original question or conjecture,
   what follows from it, and what remains open.
6. **Reusable pieces and layout**: lemmas and kits others can reuse (see [`toolkit/`](../toolkit/README.md)), and a map of
   the Lean file.
7. **How the proof was found**: a dated chronicle of the main steps and the routes set aside.
8. **Prior work, verification and credits**: earlier and related work, how to reproduce the check, the original
   question, the Left to Solve page, the merged pull request, and credits.

**ONE_PAGER.md** is about one page for a general reader: the question, why anyone cares, what was done
and how in everyday words, and what it means.

## Independent publications

- [erdos-967 · Finite sums in the Erdős–Ingham problem](erdos-967-finite/README.md). Lean 4.34.1 [checked both proofs end to end](erdos-967-finite/VERIFY.md), for all finite sets and separately for $\{2,3,5\}$.
- [Fejes Tóth's conjecture · Sums of angles between lines in four and more dimensions](fejes-toth-angles-between-lines-4d-and-up/README.md). Proved for all but finitely many numbers of lines in each of the dimensions 4 to 52, with written proofs and partly with computer checks. Lean 4.33.1 [checked two large families in every dimension](fejes-toth-angles-between-lines-4d-and-up/VERIFY.md).
- [The Lih–Wang permanent conjecture · One coin for everybody, or one coin each?](lih-wang-permanent-conjecture/README.md). Proved for every order from 10,400 up and for the orders 6 to 11, and for the orders in between for all matrices far from the even matrix, all matrices close to it and fifteen further classes, with written proofs and [computer checks](lih-wang-permanent-conjecture/VERIFY.md), not yet in Lean.

## Published from Left to Solve

- [mo-234062 · The Nikolov–Rafailov conjecture: when does a sum of distances never change?](mo-234062-nikolov-rafailov-conjecture/README.md) (Nikolov and Rafailov, 2012)
- [mo-452479 · Three primes in arithmetic progression: how fast does their weighted number grow?](mo-452479-three-primes-with-equal-gaps/README.md) (MathOverflow, 2023)
- [mo-107534 · Ratios of consecutive power sums are log-convex](mo-107534-log-convexity-of-power-sum-ratios/README.md) (van de Lune–te Riele conjecture, 2005)
- [erdos-122 · Erdős's claimed τ case of Problem 122: the values n + τ(n) cluster](erdos-122-clusters-of-n-plus-tau-n/README.md) (Erdős, 1997)
