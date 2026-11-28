# Why the two directions stop at the next layer

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

Fix $E=\mathbb Q(\sqrt{-7})$ and the splitting field $F$ of $r^3-5r-5=0$. Use the cubic character $\theta:G_E\to\langle\xi\rangle$ with coefficients in $O_0=\mathbb Z_{17}[\xi]$ and residue field $k=\mathbb F_{289}$. Take the normalized rank-one Selmer datum with strict condition at 17, $\gamma$ in inertia over 5, and baseline $\beta=0$. Put the two primes of norms $q_1=2869771,\ q_2=12622943$ and their conjugates in the allowed ramification set. The order-289 auxiliary characters are the explicit $\lambda_1,\lambda_2$ obtained by reducing finite ideles at the respective primes. This fixes the datum, support and both exponent maps throughout the calculation. [Field, class number and local conditions](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/cubic-line.md) · [Prime generators and character construction](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/two-prime-comparison.md)

For any $x^{289}=y^{289}=1$, let $\psi=x^{\lambda_1}y^{\lambda_2}$. We compute the normalized length of the genuine divisible-coefficient cocycles of $\theta\psi$. Normalization requires $c(\gamma)=0$. The local condition above 17 requires $c$ to vanish on its decomposition group. All the twists under consideration are trivial there. The value of the length is respectively **4**, **1/8**, or **1/136** according as $\psi$ has order 1, 17, or 289. Independence of the two auxiliary inertia characters makes the order of $\psi$ the larger of the two coordinate orders. [Definition of the length in the maintained project](https://github.com/leanprover-community/riemann-hypothesis/blob/d1a410f7e8ff5acdddead5b7dc1681da40735781/src/New/Congruences/Selmer/Line.lean)

## Two residual directions and a new measurement

On $G_F$ the residual cocycle is an additive character. Conjugation by $\mathrm{Gal}(F/E)=C_3$ acts through $\bar\xi$. Each $q_i$ splits completely in $F$. On the two conjugate $C_3$-orbits above $q_i$ let $t_+,t_-$ be the two local readings on a generator of $\mathbb F_{q_i}^{\times}$. Write
$$ Z_i=t_++t_-,\qquad W_i=\bar\xi t_++\bar\xi^2t_-. $$
The change of coordinates is invertible. Use the cyclic orders of the three roots given in the [arithmetic table](frobenius-rows.md). The two global 17-units $r+1$ and $r+3$ impose all the relations between the four inertia coordinates. With both primes present these give
$$ (Z_2,W_2)=(2Z_1,\,10Z_1-W_1). $$
Thus the first two readings determine the entire normalized residual cocycle. Every pair $(Z_1,W_1)$ occurs. This holds over every extension of $k$. It follows from the ray class sequence, the strict local condition at 17 and $17\nmid h_F$. The ordinary units have one copy of the chosen cubic eigencharacter, the valuations at the three places over 17 add one, and the two exhibited unit rows are independent. [Proof of the residual calculation](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/two-prime-comparison.md) · [Ray class sequence, Milne, *Class Field Theory*, V.1.7](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159)

There is another local measurement. Use the same two coordinates for the values on the rational uniformizer $q_1$ under local reciprocity. In terms of $(Z,W)=(Z_1,W_1)$ the resulting **Frobenius** values are
$$ (15Z+6W,\ 2Z+W). $$
To compute them, take principal elements in the cubic field having norm $\pm q_1$. Their valuations supply one copy of each wanted uniformizer reading. The residue logarithms of their unit parts give the rest of the principal-idele equation. The calculation, including division by $q_1$ at the valuation-one places, is exhibited separately. [Principal generators and Hensel lifts](frobenius-rows.md) · [Lean arithmetic](FrobeniusRows.lean)

Choose a primitive root $u$ of the larger coordinate order and write $(x,y)=(u^i,u^j)$. For a nontrivial twist, $(\bar i,\bar j)\ne(0,0)$ in $\mathbb F_{17}^2$. At the first place the leading inertia exponent of the twist is $\bar i$. The leading exponent on its uniformizer is $9\bar i+14\bar j$. At the conjugate place both signs reverse. The factor 14 is the other prime's measurement of $\bar\pi_1/\pi_1$. The full log is 235 modulo 289. The self-reading is the log of $\bar\pi_1^2$. This uses the rational uniformizer $q_1=\pi_1\bar\pi_1$ at both places. [Reciprocity readings in both directions](CrossReadings.lean)

## The first lift would require a square root of six

Let $A$ be any coefficient ring large enough to contain $O_0$ and both roots, with uniformizer $\varpi$, residue field $\kappa$, and $e=v_A(17)$. Write $d=v_A(u-1)$. The identity $\Phi_{17^h}(1)=17$ and the equality of depths of the primitive roots give
$$d=e/\varphi(17^h),\qquad h=1\ \text{or}\ 2.$$
This is a positive integer. Every twist value is one modulo $\varpi^d$. We examine the **very next quotient** $B=A/(\varpi^{d+1})$. It has characteristic 17, and the square of the ideal generated by $\varpi^d$ in $B$ is zero. The leading coefficient of $u^n-1$, divided by $\varpi^d$ and reduced, is $\eta\bar n$, where $\eta=\overline{(u-1)/\varpi^d}$ is a unit independent of $n$.

At either place above $q_1$ the cubic character is trivial. A local cocycle gives the affine action $v\mapsto c(g)+\psi(g)v$ in $B$. On inertia $\psi(g)=1+n$ with $n^2=0$. The seventeenth iterate is the identity: the linear part is one and the translation coefficient is $17+\binom{17}{2}n=0$. The action on inertia is tame because $q_1\ne17$. Frobenius raises its cyclic tame image to the $q_1$th power. Since $q_1\equiv1\bmod17$, this image commutes with Frobenius. Evaluating the two affine products on zero gives
$$ (\psi(\phi)-1)c(t)=(\psi(t)-1)c(\phi) \quad\text{in }B. $$
Here $t$ is the local unit reading and $\phi$ the uniformizer reading, chosen with compatible reciprocity conventions. Inverting both Frobenius readings leaves this equation unchanged. Division by $\varpi^d$ gives an equation in $\kappa$. The common unit $\eta$ cancels. This argument also covers the case in which one coordinate is already trivial at this layer. [Tame first-order relation](FirstVariation.lean) · [Reduction to the residue determinant](LocalReading.lean) · [Project’s tame-inertia action](https://github.com/leanprover-community/riemann-hypothesis/blob/d1a410f7e8ff5acdddead5b7dc1681da40735781/src/Lib/ClassField/Places/TameInertia.lean)

Substitute the two measured Frobenius values into this local equation. A residual reading which lifts must satisfy
$$ (9\bar i+14\bar j)\binom{Z}{W} =
 \bar i\begin{pmatrix}15&6\\2&1\end{pmatrix}\binom{Z}{W}. $$
If $\bar i=0$, then $14\bar j\ne0$ and both readings vanish. If $\bar i\ne0$, a nonzero reading would make $t=9+14\bar j/\bar i$ an eigenvalue of the displayed matrix. Its characteristic polynomial is $t^2-16t+3$. Such a root would give
$$ (2t-16)^2=16^2-12\equiv6\pmod{17}. $$
The squares modulo 17 are $0,1,2,4,8,9,13,15,16$. The necessary eigenvalue belongs to the prime field because $i,j$ are exponents of powers of the same root of unity. The coordinates $Z,W$ can lie anywhere in $\kappa$. An invertible matrix over the prime field remains invertible there. Hence the residual reading of **every** cocycle at depth $d+1$ is zero. [Prime-field determinant](FrobeniusRows.lean)

## How that single missing layer determines the entire length

A cocycle modulo $\varpi^{d+1}$ reducing to zero has every value divisible by $\varpi$, so multiplication by $\varpi^d$ kills it. Division by $\varpi^{d+1}$ identifies this finite-coefficient module with the $\varpi^{d+1}$-torsion in the divisible-coefficient module. Each divisible-coefficient cocycle has finite order because its locally constant values on the compact Galois group have a common denominator. If a cocycle had order greater than $\varpi^d$, multiplying by a power of $\varpi$ would produce one of order exactly $\varpi^{d+1}$. The first-lift calculation excludes it. The full module is therefore precisely its $\varpi^d$-torsion. [One-step proof](PowerPlateau.lean)

At depth $d$, $\psi=1$ and $17=0$. Since $O_0$ is unramified, all the coefficient data of the cubic line reduce through $k=O_0/(17)$ into $A/(\varpi^d)$. Its local and normalizing conditions are zero restrictions. A basis of the residual solution space of dimension two extends to a basis of the solution module over this finite $k$-algebra. To see surjectivity directly, expand a cocycle in a $k$-basis of the coefficient algebra. Every coordinate still satisfies the same rows and is locally constant. The two residual basis vectors expand each coordinate. Recombining gives the claimed expression. Applying $k$-linear functionals to a putative relation proves their independence. Thus the full module is isomorphic over $A$ to $(A/\varpi^d)^2$. [Coefficient-algebra basis proof](CoefficientBasis.lean) · [Length at the last layer](ExactDepth.lean)

The ordinary length is $2d$. Normalizing by $e$ gives $2/272=1/136$ for a twist of order 289 and $2/16=1/8$ for order 17. This holds in **every** sufficiently large coefficient ring. It supplies the project's eventual length.

## The untwisted point

With $\psi=1$ the restriction to $G_F$ is an additive character on the 17-primary ray group, with the primes above 17 split. At 5, restriction to the kernel of $\theta$ is unramified at every finite precision. The local residue unit group there has order 24, the principal units are pro-5, and a valuation character is killed by the cubic action because $\xi-1$ is a unit. Outside the two selected prime pairs the other inertia conditions apply as before. Averaging over $C_3$ and normalization at $\gamma$ identify the desired cocycles with the $\theta$-equivariant characters. These arguments work for the divisible 17-primary coefficients as well.

Each of the twelve split local residue groups has 17-primary part of order exactly $289$. The ordinary class group has order prime to 17, so the local groups generate the 17-primary quotient. In the chosen cubic eigencharacter there are four coordinates over $O_0/(289)$ before imposing 17-units. The 17-adic completion of the global 17-unit group is torsion-free and has two copies of the chosen eigencharacter after extending to $O_0$. This follows from the rank-two ordinary units and the three valuations permuted by $C_3$. The valuations have index prime to 17 in the three-prime lattice since $17\nmid h_F$. The independent mod-17 readings of $r+1$ and $r+3$ make them a basis of that projected 17-unit lattice by Nakayama’s lemma. Commuting projection with reduction is justified by the idempotent with denominator 3, a unit.

The two matrices of these units lift modulo 289 to
$$ M_1=\begin{pmatrix}203&273\\181&148\end{pmatrix},\qquad
 M_2=\begin{pmatrix}21&154\\249&12\end{pmatrix}. $$
Their determinants are 283 and 54 modulo 289, both units. The kernel of $M_1v_1+M_2v_2=0$ is free of rank two over $O_0/(289)$. The explicit transfer is $Z_2=257 Z_1+51 W_1$ and $W_2=95 Z_1+254 W_1$. The same equations describe the character values in the 289-torsion of $\mathrm{Frac}(A)/A$, since division by 289 identifies that torsion with $A/(289)$. Two copies have raw length $4e$, or normalized length **4**. [Full-modulus logs and linear equations](CrossReadings.lean) · [Global reciprocity, Milne, *Class Field Theory*, V.5](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=187)

## Checks on the interpretation

The integer 6 acquires a square root in $k$: $7(1+2\bar\xi)$ squares to 6. Allowing an arbitrary $k$-valued slope opens two exceptions to the first-prime eigenvalue test. The second prime supplies a different matrix and rules out both at precision two. [The arbitrary-point argument](arbitrary-points.md) The exponent actually read from a 17-power root lies in $\mathbb F_{17}$. Likewise, when inertia moves in the first layer it contributes the term $(\psi(t)-1)c(\phi)$. Dropping that term would give a different local test. [Finite arithmetic and a moving-inertia control](mixed_depth.py)

The identification of the explicit number field, its ray group, its local reciprocity values and this particular global Selmer datum is proved on paper. Lean proves the finite arithmetic, the local lifting mechanism and the coefficient-length statements with their displayed hypotheses. [Return to the result and the degree-two readout](README.md)
