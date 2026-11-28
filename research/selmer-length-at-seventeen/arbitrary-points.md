# The universal DVR bound at the actual precision

Take the same two primes, cubic datum, coefficient ring $O_0=\mathbb Z_{17}[\xi]$, and integer polynomial
$$P(X,Y)=17^4+8X^2+11XY+9Y^2.$$
At $M=2$ the project's **BoundsSelmer** quantifies over every characteristic-zero DVR $A$, every unital homomorphism $O_0\to A$, and every pair $X,Y\in A$. In particular the evaluated scalar weight may fail to multiply over $A$. We obtain a formula for the actual finite-coefficient module at these points. [Universal predicate on the maintained branch](https://github.com/leanprover-community/riemann-hypothesis/blob/d1a410f7e8ff5acdddead5b7dc1681da40735781/src/New/Congruences/Selmer/Line.lean)

Write $e=v_A(17)$, and use $v_A(0)=\infty$. If 17 is a unit the coefficient quotient $A/17^M$ is zero. Otherwise $A$ has residue characteristic 17, and reduction of $O_0$ induces an embedding $k=\mathbb F_{289}\hookrightarrow\kappa_A$. Its uniformizer is 17 in the source. For $M=1,2$ the result is
$$
 \operatorname{length}_A \operatorname{Sel}_{A/(17^M)}(X,Y)
   = 2\min\{v_A(X),v_A(Y),M e\}.
$$
Only this finite-precision assertion is needed for the universal bound at level two. The honest-root result in the companion paper concerns the divisible-coefficient length.

## Why two primes matter over an arbitrary residue field

Set $d=\min(v_A(X),v_A(Y))$. Suppose first that $0<d<Me$. Choose a uniformizer $\varpi$, and write $i=\overline{X/\varpi^d}, j=\overline{Y/\varpi^d}$. These elements of $\kappa_A$ can have an arbitrary ratio. Although $6$ has no square root in the prime field, it acquires one in $k$. The first-prime eigenvalue argument alone leaves two possible slopes after scalar extension.

The second prime supplies two additional equations. Its inertia readings, in the coordinates of the first, are $(2Z,10Z-W)$. Its Frobenius readings are $(3Z+2W,13Z+3W)$. These come from three principal elements.

| $(a,b,c)$ for $a+br+cr^2$ | Norm | Unit logs at $q_1$ | Unit logs at $q_2$ |
| --- | ---: | --- | --- |
| (−283, −4, 111) | 12,622,943 | (8,13,4) | (14,7,13) |
| (247, 115, 23) | 12,622,943 | (10,7,8) | (16,10,8) |
| (−272, −88, 1) | −12,622,943 | (5,7,13) | (3,10,4) |

The uniformizer slope there is $6i+9j$ and the inertia slope is $j$. Conjugating a place negates both. The first-order conditions at the four places have coefficient matrices, both acting on $(Z,W)$,
$$
 (9i+14j)I-i\begin{pmatrix}15&6\\2&1\end{pmatrix},\qquad
 (6i+9j)\begin{pmatrix}2&0\\10&-1\end{pmatrix}
      -j\begin{pmatrix}3&2\\13&3\end{pmatrix}.
$$
Their determinants in characteristic 17 are
$$ D_1=8i^2+11ij+9j^2,\qquad D_2=13i^2+5ij+8j^2. $$
The identity $8D_2-13D_1=-j(i+2j)$ excludes every common projective zero over **any** field of characteristic 17. If $j=0$, then $D_1=8i^2$. If $i=-2j$, then $D_1=2j^2$. Either case forces $(i,j)=(0,0)$, contrary to the definition of $d$. Thus at least one measured prime gives an invertible matrix. [Finite readings](FrobeniusRows.lean) · [Two-prime elimination](TwoPrimeDetector.lean)

## The finite quotient

The evaluated weight is $w(g)=(1+X)^{[\lambda_1(g)]}(1+Y)^{[\lambda_2(g)]}$, with the representatives in $0,\ldots,288$. In $B=A/\varpi^{d+1}$ the increments square to zero and multiplying an increment by 289 gives zero. Thus $(1+X)^{289}=(1+Y)^{289}=1$ there. The weight defines a genuine character at this precision for every point in this case. [Root relation at the next precision](UniversalPoint.lean)

Moreover $289=0$ in $B$ since $d+1\le Me\le2e$.

For a putative cocycle at this next level, the affine inertia action has exponent dividing 289. Its scalar part at the completely split places is $1+n$ with $n^2=0$. In 289 iterates the translation coefficient is $289+\binom{289}{2}n=0$, since $\binom{289}{2}=144\cdot289$. Both $q_1,q_2$ equal one modulo 289. Frobenius therefore commutes with the affine inertia in this quotient by the tame relation. Evaluating the commuting products and dividing by $\varpi^d$ gives exactly the two matrices above, even when $17$ itself is nonzero in $B$. [Tame relation for an odd annihilator](FirstVariation.lean) Every such lift has zero residue. Consequently the Selmer module at precision $17^M$ is killed by $\varpi^d$: a class of larger order could be scaled to exact order $\varpi^{d+1}$, lifted through the injection $A/\varpi^{d+1}\longrightarrow A/(17^M)$, and would have nonzero residue in that smaller coefficient module.

On the $\varpi^d$-torsion the twist acts trivially. The untwisted ray calculation gives two copies of $A/\varpi^d$. Indeed the 17-primary ray group is generated at the split primes by groups of order dividing 289. The two 17-unit rows are independent already in the residue field, hence span the full cubic eigencharacter part of the global 17-unit relations over $O_0$. Their matrix over $O_0/(289)$ has an invertible two-by-two minor. Taking values in any $A$-module killed by 289 therefore gives two unrestricted coefficient coordinates. Compactness ensures every locally constant character has finite image even for an infinite residue field. This yields length $2d$. [Full integral unit matrix and untwisted computation](next-layer.md)

If $d\ge Me$, both increments are zero in $A/(17^M)$ and the same untwisted computation gives length $2Me$, including the origin. If $d=0$, some increment $X_i$ has nonzero residue. Choose an inertia element whose $i$th coordinate is one and whose other coordinate is zero. Comparing the two bracketings of the cocycle equation at its $(289-1)$st and first powers shows $((1+X_i)^{289}-1)c(g)=0$ for every $g$. The original cubic matrix action is invertible and cancels. In the residue field that factor is $\overline{X_i}^{289}\ne0$ by Frobenius. A unit kills every cocycle, giving length zero. This last case explicitly treats a point at which the scalar weight need not be a character. [Associativity and coordinate inertia](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/RootTorsion.lean)

Every term of $P$ has valuation at least $\min(4e,2d)$. The ultrametric inequality now gives $\operatorname{length}_A\operatorname{Sel}_{A/(17^M)}(X,Y)\le v_A(P(X,Y))$ for $M=1,2$. The formal packaging uses this common depth and divisibility of every summand of $P$. [Bound in the actual all-points predicate](UniversalPoint.lean)

On arbitrary points cancellation can make this inequality strict. At honest roots the first-prime test gives the exact divisible length, including the constant term at the origin.

For $M>2$ the case $d=2e$ can reach a layer at which the residue cardinalities differ from one by a nonzero multiple of $\varpi^{2e}$. The two homogeneous matrices above no longer express the whole next-layer relation. That higher-precision universal claim remains open here.
