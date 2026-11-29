# The coefficient layer that still sees the prime norm

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

Fix the earlier rank-one cubic datum over $E=\mathbb Q(\sqrt{-7})$ at 17. Its character field $F$ is the splitting field of $r^3-5r-5$, and its coefficient ring is $R=\mathbb Z_{17}[\xi]$, with $\xi$ a primitive cube root. Take the strict local condition at 17 and the normalization on the chosen inertia element above 5. The two auxiliary places have rational norms $q_1=2869771,\ q_2=12622943$. Their order-289 anticyclotomic exponent characters, support and chosen prime generators are fixed throughout. [Field, ramification and class-number bound](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/cubic-line.md) · [Explicit place and character data](https://github.com/Grativy6/riemann-hypothesis/blob/e0438e3503da10e3158e77c1af3cbf0bc407bc65/research/selmer-length-at-seventeen/frobenius-rows.md)

Let $A$ be any characteristic-zero discrete valuation ring over $R$, with $v=v_A$, $v(0)=\infty$, and let the point be $(X,Y)\in A^2$. The assertion, for every $M\ge0$, is
$$
 \operatorname{length}_A\operatorname{Sel}_{A/(17^M)}(X,Y)
     =2\min\bigl(v(X),v(Y),2v(17),Mv(17)\bigr).
$$
At $M=0$ the length is zero. If 17 is a unit in $A$, every quotient in the formula is zero. Assume from now on that $e=v(17)>0$. The residue field $\kappa$ has characteristic 17 and receives an embedding of $\mathbb F_{289}$. A change of coefficient ring may send the cubic root to its conjugate. The identities below work for either primitive cube root in $\kappa$.

## What determines a residual cocycle

In the kernel field $F$ a residual cocycle restricts to an additive character transforming under the cubic group by $\bar\xi$. At each rational prime let $t_+,t_-$ be its local unit readings in the two conjugate cyclic orbits. Define $Z=t_++t_-$ and $W=\bar\xi t_++\bar\xi^2t_-$. This is invertible. In these coordinates a normalized residual cocycle is determined by the first prime's $(Z,W)$. At the same two primes its inertia and uniformizer readings are as follows.

| Rational prime | Inertia readings in trace coordinates | Uniformizer readings |
| --- | --- | --- |
| $q_1$ | $(Z,W)$ | $(15Z+6W,\ 2Z+W)$ |
| $q_2$ | $(2Z,\ 10Z-W)$ | $(3Z+2W,\ 13Z+3W)$ |

Every pair in $\kappa^2$ occurs. The ray class sequence on $F$, the strict condition at 17 and $17\nmid h_F$ reduce the calculation to local unit groups and the global 17-units. The units $r+1,r+3$ give the two independent equations at the residue level. The uniformizer readings come from principal elements of norm $\pm q_i$ in $\mathbb Q(r)$, using their unit parts after lifting the residue roots modulo $q_i^2$. The untwisted calculation at full modulus 289 gives two independent copies of any coefficient module killed by 289. In particular this holds for $A/(\varpi^j)$ when $j\le2e$. It follows from an invertible unit minor over $R/(289)$ and remains valid for infinite residue fields. [Residues of all six principal elements](https://github.com/Grativy6/riemann-hypothesis/blob/e0438e3503da10e3158e77c1af3cbf0bc407bc65/research/selmer-length-at-seventeen/frobenius-rows.md) · [Integral unit matrix and untwisted ray argument](https://github.com/Grativy6/riemann-hypothesis/blob/e0438e3503da10e3158e77c1af3cbf0bc407bc65/research/selmer-length-at-seventeen/next-layer.md)

## Keep the norm through the next quotient

Set $h=\min(v(X),v(Y),2e)$. At $h=0$ there is a unit coordinate. Independent inertia for that coordinate and associativity force $((1+X_i)^{289}-1)c(g)=0$. Its residue is $\bar X_i^{289}\ne0$, so all cocycles vanish even when the evaluated weight fails to multiply. [Unit-coordinate proof in the actual point module](https://github.com/Grativy6/riemann-hypothesis/blob/e0438e3503da10e3158e77c1af3cbf0bc407bc65/research/selmer-length-at-seventeen/UniversalPoint.lean)

For $h>0$ choose a uniformizer $\varpi$ and reduce the three quantities
$$ i=\overline{X/\varpi^h},\qquad j=\overline{Y/\varpi^h},\qquad s_0=\overline{289/\varpi^h}. $$
At least one is nonzero, including when both coordinates vanish. In $B=A/(\varpi^{h+1})$, products of any two increments are zero and 17 kills each increment. Thus $1+X$ and $1+Y$ are genuine 289th roots in $B$. The evaluated weight defines a true character in this quotient. Its first-order exponent at any element is the corresponding linear combination of $i,j$ with coefficients in $\mathbb F_{17}$. Deep in the disk, 289 itself can be nonzero in $B$. [Evaluation and cancellation at the actual layer](PointLayer.lean)

At either chosen place the cubic line is trivial. Write $\chi$ for its twist locally. A cocycle with values in $B$ acts affinely by $v\mapsto c(g)+\chi(g)v$. The ideal of scalar increments squares to zero, and $17^3=0$ in $B$ because $h+1\le2e+1\le3e$. Each affine inertia element has exponent dividing $17^3$ by the geometric sum for that odd exponent. The residual characteristic of the place differs from 17, so the action factors through tame inertia. For an arithmetic Frobenius $\phi$ and inertia element $t$, Frobenius conjugates the affine action of $t$ to its $q_i$th power. Its linear part is still $\chi(t)$ since $q_i=1\bmod17$. Its translation coefficient is $q_i+\binom{q_i}{2}(\chi(t)-1)=q_i$, since $17\mid\binom{q_i}{2}$. Evaluation at zero therefore gives
$$
       (\chi(\phi)-q_i)c(t)=(\chi(t)-1)c(\phi).
$$
This retains exactly the term needed at $h=2e$. In particular,
$$ q_1=1+289\cdot9930,\qquad q_2=1+289\cdot43678,\qquad (9930,43678)\equiv(2,5)\pmod{17}. $$
[Unshortened tame relation](CardinalityLayer.lean) · [Project's local reciprocity convention](https://github.com/leanprover-community/riemann-hypothesis/blob/506a1650003af3f636e604e064fd1e316dabb4a0/src/Lib/ClassField/Local/ArtinMap.lean)

## The sign at the other place

The project sends a uniformizer to the **inverse** of arithmetic Frobenius. The earlier numerical tables used the Artin image of a uniformizer. Let $\sigma=\phi^{-1}$ be the inverse-Frobenius lift of that image. Both the residual additive cocycle on the local decomposition group and the twist exponents factor through its abelianization, so the table gives their readings on this lift. The cocycle identity gives $c(\sigma)+\chi(\sigma)c(\phi)=0$. Multiply the arithmetic equation by $-\chi(\sigma)$ to obtain
$$ (q_i\chi(\sigma)-1)c(t)=(\chi(t)-1)c(\sigma). $$
At first order the coefficient on the left is the character increment **plus** $q_i-1$, since the product of the two increments vanishes. Write $s=-s_0$ in the matrix below. The uniformizer readings then have the form $(a-k_i s)t=b f$ used by the chart. The sign of this third coordinate has no effect on its rank and matters when specifying an actual point. [Reciprocity normalization, lines 629–637](https://github.com/leanprover-community/riemann-hypothesis/blob/506a1650003af3f636e604e064fd1e316dabb4a0/src/Lib/ClassField/Local/ArtinMap.lean#L629) · [Derivation for the inverse Frobenius lift and its leading coefficient](UniformizerReading.lean)

At the first positive place, the local exponents of $\chi$ on a unit generator and a uniformizer are $i$ and $9i+14j$. At the second they are $j$ and $6i+9j$. Conjugating reverses both character exponents. The norm $q_i$ is the same at the conjugate place, so its contribution keeps its sign in the equation before the two sides are combined. In particular when $s\ne0$ it cannot be canceled by changing the sign of one entire equation.

For the orientation, label the three residue roots in the order used by the preceding unit calculations. At each prime the cyclic Vandermonde product $(r_0-r_1)(r_1-r_2)(r_2-r_0)$ equals $5(2\omega-1)$, with $\omega$ evaluated at the chosen positive prime of $E$. The values after division by 5 are 522,929 and 6,248,841, respectively. Thus the positive signs at the two primes belong to the same root-ordering convention. A simultaneous reversal changes the common orientation. [Exact orientation and norm checks](CriticalMinors.lean)

Put $D=1+2\bar\xi$, so $D^2=-3$ and $D$ is a unit. Negating the second member of a conjugate pair acts on the trace coordinates via
$$ \frac1D\begin{pmatrix}1&2\\-2&-1\end{pmatrix}. $$
Indeed $D(t_+-t_-)=Z+2W$ and $D(\bar\xi t_+-\bar\xi^2t_-)=-2Z-W$. Substituting the measured uniformizer readings into the four local equations gives
$$
 \begin{pmatrix}
 -6Z-6W&14Z&-2Z-4W\\
 -2Z+8W&14W&4Z+2W\\
 12Z&15Z-2W&-110Z+10W\\
 60Z-6W&77Z-12W&70Z-5W
 \end{pmatrix}
 \begin{pmatrix}D i\\D j\\s\end{pmatrix}=0 .
$$
This also covers the earlier homogeneous case $s=0$. [Derivation from the four signed local readings](FourReadings.lean)

Let $m_0,m_1,m_2,m_3$ denote the determinants of the three-row selections $123,124,134,234$. In row order their coefficients on $(Z^3,Z^2W,ZW^2,W^3)$ modulo 17 are
$$
\begin{pmatrix}
1&11&14&16\\
13&11&5&1\\
2&3&2&16\\
11&8&0&6
\end{pmatrix}.
$$
Consequently
$$ Z^3=7m_0+11m_1+5m_3,\qquad W^3=6m_1+2m_2+8m_3. $$
The full matrix has the nonzero vector $(Di,Dj,s)$ in its kernel. Every three-row minor must vanish. The two identities force $Z=W=0$ over **every** possible residue field. The first prime by itself would allow $(Z,W)=(1,0)$ with $(Di,Dj,s)=(2,1,1)$. The second then reads $(14,12)$ on the two leftover rows. [Proof of both cube identities and the obstruction](CriticalMinors.lean)

### Both primes can miss at the very same point

In the source ring put $X=-289(9+\xi)$ and $Y=-289(5+10\xi)$, with $\varpi=17$. Here $h=2$ and $s_0=1$. The identities $D(9+\bar\xi)=7$ and $D(5+10\bar\xi)=2$ identify the three matrix coordinates with $(-7,-2,-1)$. We can multiply them all by $-1$ to read $(7,2,1)$. The first pair of equations reduces to $Z+5W=0$ and seven times that equation. The second reduces to $4Z+6W=0$ and eight times that equation. Each pair allows an entire line. The first has $Z=12W$ and the second has $Z=7W$. Their intersection forces $5W=0$ in characteristic 17, so only the zero reading survives.

An independent enumeration started with separate signed unit and uniformizer values at the four places. Among all 83,811 projective choices $(i,j,s_0)$ over $\mathbb F_{289}$, each single prime missed 290 directions. Both single-prime matrices lost rank at exactly one common projective direction, the point just displayed. Their combination still had full rank there. The two cube identities supply the proof over larger residue fields. [Finite enumeration](critical_primes.py) · [The two surviving lines individually](CriticalMinors.lean)

## From a stopped reading to the entire module

The only residual cocycle with $Z=W=0$ is zero. Every cocycle with coefficients in $A/\varpi^{h+1}$ therefore takes values divisible by $\varpi$. Multiplication by $\varpi^h$ kills it. In the divisible module with coefficients in $\mathrm{Frac}(A)/A$, an element of larger order would give one of order exactly $\varpi^{h+1}$ by multiplying by a power of $\varpi$. Elements have bounded denominator individually by local constancy on the compact Galois group. Division by $\varpi^{h+1}$ identifies the corresponding torsion with the finite quotient while preserving all cocycle, inertia and normalization rows. This comparison works for any fixed matrix-valued function at the point. [Exact coefficient transport and all later levels](SelmerCutoff.lean)

Modulo $\varpi^h$ the twist weight is one, and $h\le2e$. The integral ray calculation supplies two copies of $A/\varpi^h$. Thus the full module is isomorphic over $A$ to $(A/(X,Y,289))^2$. In this expression $(X,Y,289)$ is the ideal generated by the three displayed elements and the exponent denotes two direct summands. Taking $17^M$-torsion truncates both summands at $Mv(17)$. This proves the finite formula for every $M$, including the entire previously open region $M>2$, $v(X),v(Y)\ge2e$. [Characterization of every bounding polynomial](bounding-polynomials.md)
