# How to check the results on the Lih–Wang conjecture

[Result](README.md) · [One-pager](ONE_PAGER.md) · [Dedicated edition](https://github.com/muhuuh/lih-wang-permanent)

## Choose a check

| Goal | Start here |
|---|---|
| See what has been checked, and by whom | [What was checked](https://github.com/muhuuh/lih-wang-permanent/blob/main/VERIFY.md#what-was-checked) |
| Repeat a computer check | [Programs and instructions in the dedicated edition](https://github.com/muhuuh/lih-wang-permanent/blob/main/VERIFY.md) |
| Read the recorded results | [Overview of all runs](https://github.com/muhuuh/lih-wang-permanent/blob/main/verification/programs.txt) |
| See the automatic checks | [Program check](https://github.com/muhuuh/lih-wang-permanent/actions/workflows/programs.yml) |

## A first check

This takes about seven minutes and checks both identities for order 6 and the numbers for the large orders. You need Git and Python 3.

```sh
git clone https://github.com/muhuuh/lih-wang-permanent
cd lih-wang-permanent
python -m pip install numpy scipy mpmath sympy numba
cd programs/orders6to8
python symbolic.py certificates/order6_half.json 4
python symbolic.py certificates/order6_curvature.json 4
cd ../large
python levels.py
python levels_second.py
```

The first two programs print a line `RESULT` that ends with `IDENTITY HOLDS`, the other two end with `ALL CHECKS PASSED`.

## Not checked yet

The proofs are written texts. A second AI agent has read all of them, but they are not checked in Lean yet, and no mathematician has reviewed them.
