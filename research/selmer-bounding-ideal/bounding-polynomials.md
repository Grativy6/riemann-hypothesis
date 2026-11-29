# Which polynomials earn the universal bound?

Let $R=\mathbb Z_{17}[\xi]$, where $\xi^2+\xi+1=0$. Fix the two-prime cubic Selmer datum of the [all-precision calculation](critical-layer.md). At precision $M$, put $m=\min(M,2)$ and $b=17^m$. For a polynomial $P\in R[X,Y]$ the maintained definition **BoundsSelmer** asks for a length inequality over every characteristic-zero DVR $A$, every coefficient map $R\to A$ and every point of $A^2$. The answer in this example is the ideal
$$ \boxed{\ \{P:\mathrm{BoundsSelmer}(P)\}=(b,X,Y)^2.\ } $$

## Three values in the original ring

Take exactly three measurements:
$$P(0,0),\qquad P(b,0),\qquad P(0,b).$$
The true length at each is $2m$ over the source ring, where $v(17)=1$. The test is that **all three values are divisible by $b^2$**. Necessity follows by inserting those three points into the universal statement.

For sufficiency write
$$P=c+aX+dY+X^2 H+XY J+Y^2 K.$$
The first measurement gives $b^2\mid c$. Subtracting it from the second and third gives $b\mid a$ and $b\mid d$. This uses $b\ne0$. The three divisibilities put $P$ in $(b,X,Y)^2$. Conversely every monomial generator of that ideal has, at an arbitrary point in $A$, valuation at least $2\min(v_A(b),v_A(X),v_A(Y))$. So do all their polynomial combinations. The length calculation gives precisely that lower threshold for the proposed bounding polynomial. At $M=0$ every polynomial passes. [Expansion and ideal equality](PolynomialBench.lean) · [Equivalence for the project's all-points predicate](ThreePointBound.lean) · [Constant and first derivatives](OriginCoefficients.lean)

For $M\ge1$, any two fixed points of $R^2$ leave a hole. There is an affine line through both with a unit coefficient on $X$ or $Y$. Indeed one coordinate difference divides the other in a DVR. If $\Delta Y=c\,\Delta X$, use $(Y-y_1)-c(X-x_1)$. In the other ordering interchange the coordinates. Coinciding points pose no problem. The line has zero value at both proposed tests and hence infinite valuation there. A unit slope violates the linear coefficient divisibility. **Three ordinary points are necessary as well as sufficient.** [Two-point counterexample for every choice of the pair](ThreePointBound.lean)

## One value over a larger coefficient ring

Take $A=R[t]/(t^3+2t+2)$. The cubic has no root modulo 17 and is therefore irreducible there. A root in the quadratic residue field of $R$ would have minimal polynomial of degree three in a space of dimension two. Thus the cubic remains irreducible after that extension. The monic lift gives a DVR with the same uniformizer and with basis $1,t,t^2$ over $R$. Both the quadratic source, presented as $\mathbb Z_{17}[\xi]$, and this cubic probe are constructed as characteristic-zero DVRs in Lean. [Concrete rings and irreducibility](ConcreteTester.lean) · [Tau Ceti's DVR theorem for adjoining a root](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/RingTheory/DiscreteValuationRing/AdjoinRoot.lean)

Evaluate at the single point $(bt,bt^2)$. After reducing modulo $b^2$, the result is $c+ba\,t+bd\,t^2$. All other terms have two explicit factors of $b$. Divisibility by $b^2$ in $A$ is equivalent to divisibility of all three basis coordinates in $R$. This one actual DVR test therefore decides the universal bound. The basis remembers which linear term was read. [One-point comparison in a power basis](CubicProbe.lean) · [Instantiated point](ConcreteTester.lean)

Degree three is also the least possible **fraction-field extension degree for one fixed test** when $M\ge1$. In any characteristic-zero DVR over $R$ with 17 a nonunit, the coefficient map is injective because every nonzero ideal of $R$ contains a power of 17. In an extension of fraction-field degree at most two, the three elements $1,x,y$ satisfy a nonzero linear relation over $\mathrm{Frac}(R)$. Clear denominators and divide the three coefficients by their common uniformizer power. At least one slope is a unit: if both slopes were in $(17)$ the remaining coefficient would also lie in $(17)$ since $x,y$ are integral in $A$. The resulting affine polynomial vanishes at $(x,y)$ and fails the universal test. If 17 is a unit the finite module is zero and that single test puts no restriction on $P$.

## A bound can have extra valuation

At $M\ge2$ the previous polynomial $P=17^4+8X^2+11XY+9Y^2$ has the exact length at all 83,521 pairs of 289th roots minus one. At the ordinary source point $(0,2023)=(0,7\cdot289)$ it reads
$$ P(0,2023)=17^4(1+9\cdot49)=17^5\cdot26 . $$
Its valuation is **5** there and the length is **4**. Thus the universal upper bound is true while equality at that point fails. The unit constant freely multiplying $17^4$ and the quadratic coefficients can matter for pointwise equality. [The earlier root table](../selmer-length-at-seventeen/README.md) · [Exact integer calculation](OriginCoefficients.lean)

Degree two is the minimum degree of a universal bound sharp at the nontrivial root assignments for $M\ge2$. An affine polynomial in the ideal has constant valuation at least 4 and both slopes divisible by 289. Its valuation at the roots is strictly greater than twice the depth of a root of order 17 or 289. More generally a polynomial in the ideal is sharp at all the root assignments precisely when its constant has valuation 4 and its quadratic part after reduction has no projective zero with both coordinates in the **prime** residue field. At an active pair of powers of the same primitive root, dividing both increments by that root minus one reads their two ordinary exponents. Higher-degree terms then have strictly greater valuation than two increments. Every nonzero prime-field direction is attained by a pair of such powers.

## How many bounding polynomials read every point sharply?

This is a different count. Here the point is fixed and we may choose the least valuation among a family of bounding polynomials. The three polynomials $b^2,X^2,Y^2$ work together at every point because the minimum of their valuations is exactly the length. The maintained existence theorem asks for a sharp polynomial at each chosen point. [Sharp-witness theorem in the maintained proof](https://github.com/leanprover-community/riemann-hypothesis/blob/506a1650003af3f636e604e064fd1e316dabb4a0/src/New/Congruences/Selmer/OneSystem.lean)

For $M\ge1$, any two universal bounding polynomials have a common point, in a permitted coefficient extension, at which both overestimate. For each polynomial use its expanded form above. If $c=b^2 c'$, $a=b a'$ and $d=b d'$, its leading reading on the three directions $(U,V,S)$ of $(X,Y,b)$ is the homogeneous ternary quadratic
$$ \bar c' S^2+\bar a' US+\bar d' VS+\bar H(0)U^2+\bar J(0)UV+\bar K(0)V^2. $$
Work over an algebraic closure of the residue field. Any two homogeneous ternary quadratics have a common projective zero. To see this, a degenerate conic contains a projective line, and a quadratic restricted to it is a binary form with a zero. A nonsingular conic in odd characteristic can be written $AC=B^2$ by diagonalizing and taking square roots in the algebraic closure. Substituting $(A,B,C)=(u^2,uv,v^2)$ into the other quadratic gives a binary quartic, which also has a projective zero. A restriction that vanishes identically allows any point on the corresponding line or conic. The same reasoning covers a zero form.

The coordinates of that common zero belong to some finite residue extension. For $S\ne0$ normalize $S=1$, take its unramified coefficient extension and put $X=b\widetilde U,\ Y=b\widetilde V$. For $S=0$ further adjoin a uniformizer $\varpi$ satisfying $\varpi^2=17$, and put $X=\varpi\widetilde U,\ Y=\varpi\widetilde V$. Then $v(b)>1$ and at least one of the two coordinates has depth one. At either point the previously displayed leading readings vanish for both polynomials. Each valuation strictly exceeds the common length. This proves the lower bound of three for **jointly sharp polynomials** over the full domain. The two-point affine-line counterexample earlier proves the separate lower bound for **testing one polynomial**.

The ideal generated by $b^2,X^2,Y^2$ already has the correct minimum valuation everywhere, although it omits $XY$ for $M\ge1$: after reduction modulo 17, $XY$ is outside $(X^2,Y^2)$. Valuation minima alone can therefore determine the ideal of all admissible bounds without identifying the literal ideal generated by a particular presentation's minors.
