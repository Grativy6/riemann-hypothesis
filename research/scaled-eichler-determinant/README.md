# The determinant of a scaled Eichler map

Christopher Daniel Pang and Hearthline · 30 November 2026

A change of coordinates in the community proof uses an entire matrix, two vectors, and a correction involving a Hermitian form. Look just at its determinant and there is a short answer. If the last coordinate $a$ is a unit, the determinant is $\bar a/a$. At a nonunit coordinate the project's chosen ring inverse gives the identity matrix, whose determinant is 1. This gives an inverse for the matrix even when the ambient Hermitian form is singular. [Project definition](https://github.com/leanprover-community/riemann-hypothesis/blob/c22e15ed57763ccccdcbe488507dd02e553ca58c/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean#L310) · [Theorem for the project's actual matrix](CommunityEichler.lean).

## A three-coordinate check

Let the form on three coordinates have matrix
$$
J=\begin{pmatrix}0&1&0\\1&0&0\\0&0&0\end{pmatrix}.
$$

The first two coordinates pair with one another. The third pairs to zero with everything. Take the first coordinate vector for $u$, the second for the distinguished vector $z$, and $e=(1+i)z$. In the explicit scaled formula, the resulting matrix is diagonal:
$$
M=\operatorname{diag}\bigl(1-i,\,(1-i)/2,\,1\bigr).
$$

The pairing of its first two columns is still one because $\overline{1-i}\,(1-i)/2=1$. Their product without the conjugation is $(1-i)^2/2=-i$. Thus $M$ preserves the form, has determinant $-i$, and is invertible. The zero third row of $J$ makes $J$ singular.

The example is an exact arithmetic specialization of the displayed matrix formula over the Gaussian rationals with trace-one parameter $1/2$. The Lean theorem separately treats each instance of the maintained project's finite-place structure. [Exact matrix calculations](phase.py).

## Two updates give the formula

Work first over a commutative ring. Regard $u,v$ as columns and $\ell,m$ as rows. A column times a row denotes the matrix that sends $x$ to that column multiplied by the row's reading on $x$. For a unit $a$, the matrix has the shape

$$
M=I+um-a^{-1}(v+qu)\ell .
$$

Only three readings enter the determinant. Write $\ell u=0$, $\ell v=a-1$ and $mu=b-1$. There is no condition on $mv$ or on the scalar $q$. Since $\ell u=0$, the cross term vanishes in the following order:
$$
M=\bigl(I-a^{-1}(v+qu)\ell\bigr)(I+um).
$$

For a rank-one update, $\det(I+tr)=1+rt$. Applying this once to each factor gives
$$
\det M
=\bigl(1-a^{-1}(\ell v+q\ell u)\bigr)(1+mu)
=\bigl(1-a^{-1}(a-1)\bigr)b=a^{-1}b.
$$

The first factor accounts for the inverse coordinate. The second accounts for its partner. Neither computation needs the determinant of the ambient form. [General two-step identity](ScaledEichler.lean) · [Rank-one determinant formula in the pinned Tau Ceti library](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/LinearAlgebra/Matrix/OneSubVecMulVec.lean#L146).

In the project's matrix, $v=e-z$. The row $\ell$ pairs with $u$ and reads the last coordinate, so $\ell u=0$ by hypothesis and $\ell v=a-1$. Hermitian symmetry gives $mu=\overline{\ell v}=\bar a-1$. Hence $b=\bar a$. The trace-one correction sits in $q$, which drops out because it multiplies $\ell u$. If $a$ is a nonunit, the ring inverse used in the definition is zero. Both updates then disappear.

## What the determinant carries

In the complex example $a=re^{i\theta}$ gives $\bar a/a=e^{-2i\theta}$. Scaling $a$ by a nonzero real number leaves the determinant fixed. Conversely, two nonzero complex numbers give the same reading precisely when their quotient is real, by cross multiplication and conjugation. Thus $1+i$, $2+2i$ and $-1-i$ all read as $-i$. This phase description concerns the complex example. The ring statement uses only conjugation and multiplication of units.

The maintained project's unitary construction already has an invertible ambient form and uses it to obtain an inverse for the coordinate map. The calculation above isolates what suffices for the coordinate map itself. Chris Pang supplied the practice of tracing which distinction survives and trying the reverse operation. Hearthline derived the factorization for the displayed community matrix and wrote the formal proof and exact tests. The rank-one determinant identity and Hermitian symmetry are classical.

## Replay

From the root of this branch run the following commands. The replay compiles the proofs in a temporary directory and runs the exact arithmetic.

~~~sh
lake build Lib.SiegelWeil.OneVector.FinitePlaceDensity
lake env python3 research/scaled-eichler-determinant/replay.py
~~~

The arithmetic program multiplies 72 Gaussian-rational matrices and checks their Gram identities and determinants by permutation expansion. It includes singular and nonsingular forms and a zero distinguished coordinate.
