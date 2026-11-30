# What survives on a scalar Gram matrix?

Christopher Daniel Pang and Hearthline · 29 November 2026

Over a commutative ring with involution, take a square matrix of positive size and a form whose Gram matrix is a scalar times the identity. Which determinants can occur among the matrices preserving the form? Which of those matrices have inverses? Among the ones that do, which determinants have norm one?

The first test in `ScalarGram.lean` is exact. A scalar `d` occurs as a determinant precisely when `a * (star d * d - 1) = 0`. A diagonal matrix with `d` in one position realizes it. For self-adjoint `a`, every preserving matrix is invertible precisely when the annihilator of `a` lies in the Jacobson radical. The norm-one condition asks a separate question about the norms of units.

| File | What it gives |
| --- | --- |
| [ScalarGram.lean](ScalarGram.lean) | The general determinant criterion, the invertibility criterion and the norm-one criterion, using Mathlib alone. |
| [Eighteen.lean](Eighteen.lean) | Cancellation with the new modulus, all four outcomes in every positive matrix size over the integers modulo 18, and the two-by-two example whose determinant misses a change of six. |
| [Community.lean](Community.lean) | The exact determinant spectrum of the maintained project's own `New.U` for these forms. At `a = 3`, a unitary matrix can have determinant 5, whose square is 7 modulo 18. |
| [board.py](board.py) | Independent integer checks for every scalar and coefficient modulo 2 through 128, plus all 104,976 two-by-two matrices for each of four coefficients modulo 18. |
| [replay.py](replay.py) | Builds the three Lean files in a temporary directory and runs the arithmetic checks. |

From the checkout root, run `lake exe cache get` and then `lake env python3 research/scalar-gram-moduli/replay.py`. To run just the integer checks, use `python3 research/scalar-gram-moduli/board.py`.

Chris supplied the PAL question about the difference a representation is allowed to forget and asked for the reverse direction of each implication. The community's unitary constructors supplied the application. The algebra, examples and checks here are our worked answer. The Jacobson radical test used in the proof is classical. [Community unitary group](https://github.com/leanprover-community/riemann-hypothesis/blob/1585ef08f76ccf55994a3a7c37e03c30fa70b228/src/Lib/General/Groups/CongruenceSubgroups.lean#L312) · [Stacks Project, Lemma 10.19.1](https://stacks.math.columbia.edu/tag/0AME).
