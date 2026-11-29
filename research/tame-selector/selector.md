# What fixes the Frobenius lift?

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

The previous example has a genuine Selmer class with readings $(1,0)$ on an inertia element $p$ and a Frobenius $f$. Replacing $f$ by $pf$ gives $(1,1)$ on the same class. The two results disagree on a slope-one equation. We traced that move into the community proof's actual choice of data. The first tied prime has slope zero. At a later prime, the auxiliary character must read zero on its own Frobenius and one on the chosen tame generator. The shift by one changes the selector reading. At matching precision **every shift invisible to this selector also preserves the cocycle readings on both sides of the tie**. [Earlier counterexample](../two-probe-selmer/SlopeChange.lean) · [Equality of tied Selmer modules](TiedStability.lean) · [Try the choices](selector-board.html)

## Two different uses of zero

The release constructs a later Frobenius by taking an initial Frobenius $f$ and multiplying it by a power of the tame generator $\tau$. In additive notation for its auxiliary character $\chi$, the exponent is $-\chi(f)$ modulo $q=\ell^N$. Since $\chi(\tau)=1$, the new lift has reading zero. Inertia multiplication preserves the Frobenius property. The construction obtains membership in the prescribed neighbourhood from the statement applying to Frobenius elements at the selected place. The structure `IsTiedPrimes` records the later prime's own zero by taking $w=v\ne P_0$ in `char_frob_eq_ite`. The distinguished prime $P_0$ has slope zero, so its tie reads only the inertia value. [Selection and tied-prime hypotheses](https://github.com/leanprover-community/riemann-hypothesis/blob/9fdaa9242f2fd98df9102392bc221a34e9bdbee7/src/New/Congruences/Selmer/AuxiliaryPrimes.lean)

Here is why checking the selector also controls a different measurement. Let $F$ be a tame monoid-valued reading whose inertia image is killed by $q$ and which is trivial on inertia near the identity. Measure $F$ and $\chi$ **together**. The tame-inertia theorem says that on any given inertia element $h$ the joint reading is a power of its value on $\tau$. If the exponent is $j$, the second coordinate reads $j\bmod q$. The first coordinate is $F(\tau)^j$, and its exponent can be reduced modulo $q$. Thus
$$F(h)=F(\tau)^{\chi(h)}.$$
The same exponent works for both readings because the theorem was applied to their product. Applying cyclicity separately to the two measurements would leave an identification to prove. [Exponent determined by the selector](TameRatio.lean)

For Frobenius lifts $f,f'$ at the same place, $f^{-1}f'$ belongs to inertia. If $\chi(f)=\chi(f')$, that difference has selector zero and $F(f)=F(f')$. In the untwisted Selmer module, the affine action of an inertial element is translation by the cocycle value whenever the linear action is trivial there. With coefficients killed by $q$ its order divides $q$. For the conjugate side the argument applies to the conjugated cocycle and representation; taking inverses then preserves the equality. This proves equality of the two actual `T.tiedSelmer` submodules when $a\mid\ell^N$ and data differ only in these Frobenius choices. The calculation allows simultaneous replacements and keeps both signs in `idOrConjInv`. It does not require reconstructing any arithmetic prime by a search. [Full module comparison](TiedStability.lean)

The point-twist caller uses a geometric-sum bound. An affine map $u\mapsto c+\alpha u$ has $q$-th iterate $u\mapsto\alpha^q u+(1+\alpha+\cdots+\alpha^{q-1})c$. At the actual point, the bound makes the sum vanish in the quotient ring, so the affine action has exponent dividing $q$ on inertia. The same selector now fixes the entire affine image of a replacement lift, including its value on zero, on both conjugate sides. Setting $\alpha=1$ in the bound also yields the explicit divisibility $\ell^M\mid\ell^N$ in the receiving ring. [Point-twist comparison with the caller's hypotheses](AtTwistedPoints.lean) · [Community caller](https://github.com/leanprover-community/riemann-hypothesis/blob/9fdaa9242f2fd98df9102392bc221a34e9bdbee7/src/New/Congruences/Selmer/Untied.lean).

## Checking the quadratic base and the prescribed generator

Our example uses $E=\mathbb Q(\sqrt{-7})$ and the sextic splitting field $F$ of $X^3-5X-5$. At $q_1=2{,}869{,}771$ the three roots reduce to 67,903, 387,238 and 2,414,630. At $q_2=12{,}622{,}943$ they reduce to 6,468,336, 7,763,401 and 11,014,149. Multiply the three linear factors modulo each prime and the cubic returns. A base decomposition element fixes these rational residues. A nonidentity cubic action would cycle all three roots, so it cannot fix these reductions. Consequently **the entire base decomposition group already lies in the sextic kernel** at either rational prime. The prime-norm descent formula gives the same residue order over the base. [Factorization and actual base groups](BaseAtAuxiliary.lean)

At each marked place, local reciprocity gives a unit representing an inertia element. Let $d$ be the local log modulo 289 of such a unit for the **prescribed base tame generator**. The root labelling and local logarithms are held fixed while the coefficient ring varies. In the ray family the positive or negative weighted input at that slot, multiplied by $d$, is precisely the generator reading. To test whether $d$ is a unit, send 17 into both orbit parameters at that prime. Either prime permits this. For the second one, the earlier transfer matrix has determinant 32 modulo 289 and $32\cdot(-9)=1\pmod{289}$. [Local reading](LocalCoefficient.lean) · [Two-prime transfer](../two-prime-ray-characters/CompatiblePair.lean)

If $17\mid d$, this normalized cocycle vanishes at the prescribed tame generator. The tame-generation criterion would then force it to vanish everywhere on inertia. But the ordinary local unit already has reading 17 times a cubic unit, which is nonzero in the actual $O/(17^2)$. This proves that $d$ is invertible at all twelve labelled places. It retains the dependence on the chosen generator, so setting $d=1$ in a numerical illustration is an explicit calibration choice. [Unit proof in the named global module](CanonicalUnit.lean)

## Both equations in the same frame

Fix the first positive place over $q_1$. Write $x,y$ for the input readings on the two unit probes and $\xi^2+\xi+1=0$. Let $n\in\mathbb Z/289$ be the offset of the chosen Frobenius from the rational-uniformiser lift. Complex conjugation reflects the global root labels by $i\mapsto j-i$. Its effect on the character is to exchange $x,y$, replace $\xi$ by $\xi^2$, and multiply both new inputs by the same unit $\xi^{-j}$. This follows from finite-idele transport and Artin functoriality on the actual character. The conjugate inverse places a minus sign on each conjugate reading, which cancels in the tie. The *same* $d$ and $n$ enter both equations. [Galois reflection](ComplexReflection.lean) · [Transport of characters](ReflectedCharacter.lean)

Put $\alpha=75+15\xi$, $\beta=68+247\xi$, and let primes on these letters replace $\xi$ by $\xi^2$. For a slope $s$ put $u=d-sn$. The two equations on the normalized ray family are exactly
$$
\begin{pmatrix}
u+s\alpha & s\beta\\
s\beta' & u+s\alpha'
\end{pmatrix}
\binom{x}{y}=0 .
$$
The release stores a tame generator and a Frobenius over the **quadratic base**. The proof relates these formulas to both values of `idOrConjInv` there. It also specializes directly to `IsAuxPrimeDataAt` at the specified closure place. [Four evaluations and the iff](PairedEquations.lean) · [Packaged auxiliary data](SlopeScope.lean)

The matrix multiplying $s$ has trace 135 and determinant 105 modulo 289. Its eigenvalues are $L=105+75\xi$ and $L'=105+75\xi^2$. Their sum is 135 and their product is 105. The vectors $(\beta,L-\alpha)$ and $(\beta,L'-\alpha)$ form a basis because $\beta$ and $L-L'$ are units. In this basis the two tests are multiplication by
$$
d+s(L-n)\quad\text{and}\quad d+s(L'-n).
$$
This is an exact description via annihilators, including when the coefficient ring has zero divisors. [Diagonalization over the receiving ring](PairSpectrum.lean)

## Where testing ordinary slopes stops

If $s$ comes from $\mathbb Z/289$, so does $u$. The determinant is $u^2+135us+105s^2$. Modulo 17 the corresponding quadratic has discriminant $6$, a nonsquare. Hence a zero requires $u=s=0\pmod{17}$; that would also make $d=0\pmod{17}$, contradicting the tame-generator test. Every ordinary slope therefore kills the entire two-coordinate ray family under **both** ties, for every arithmetic lift.

The released slope has values in $O$, whose reduction can be larger. In the full coefficient ring $L-n$ is a unit, and the finite slope $s=-d/(L-n)$ leaves the first eigenline intact. It lifts from $O/(17^2)$ to an actual element of $O$. We construct a member of the actual untied Selmer module with a **unit** tame-generator reading that satisfies both conjugate equations for that slope at this place. Its slope lies outside the prime subring. The two displayed scalars determine the kernel on this ray family. Conditions at other primes and membership of a complete chosen tuple of tied-prime data still require their own inputs. [Integer test and nonzero coefficient-ring witness](SlopeScope.lean)

For the board ring $(\mathbb Z/289)[T]/(T^2+T+1)$, set $d=1,n=0$. The two full-line slopes are $41+42T$ and $288+247T$. Each has 288 other lifts of its residue modulo 17. Those lifts preserve multiples of 17 in that eigenmode. The other 82,943 slopes preserve only zero. These counts concern the displayed finite ring. [Exact arithmetic replay](selector_checks.py)

## What one extra digit changes

Take $B=\mathbb Z/4913$. At the same rational prime, $q_1\equiv579\pmod{4913}$ and $579\equiv1\pmod{289}$. Let inertia $p$ translate by one and let a tagged Frobenius $f$ send $x$ to $579x+1$. An unramified additive tag records one for $f$ and zero for $p$. The selector is the translation part reduced modulo 289 minus that tag. It is a homomorphism because every permitted linear part reduces to one. The translation part itself is a cocycle for the linear action on $B$.

Both $f$ and $p^{289}f$ have selector zero and conjugate $p$ to $p^{q_1}$. The full cocycle reads 1 and 290, respectively, while $p$ reads 1. Slope one therefore accepts the first lift and rejects the second. This finite affine model isolates the precision condition. Its inertia action has order 4,913. At precision 4,913 the point-twist geometric-sum hypothesis also fails its test at one for this model, since 4,913 does not divide 289. [Finite affine model](PrecisionBoundary.lean)

## Provenance and remaining question

Christopher Daniel Pang's PAL, PECAN and PEA distinction between a permitted move and the authority to reuse its output guided the comparison of a raw Frobenius with a selected one. His request to reverse each direction led to carrying the conjugate inverse and the actual generator through the same calculation. The core fields, cocycle definitions, auxiliary data and reciprocity theorem belong to the maintained project. The concrete two-prime family and principal-element data come from the preceding Pang–Hearthline chapters. A shared argument about local triviality of affine actions is also a contribution to the community proof. [Community PR #11090](https://github.com/leanprover-community/riemann-hypothesis/pull/11090) · [Previous one-place calculation](../two-probe-selmer/one-place.md) · [Corpus and audit history](https://github.com/Grativy6/rh_proof_redteam)

A remaining arithmetic question is which numerical $d,n$ the full pair of auxiliary data realizes at these two particular primes. The cross-prime character readings, the first prime's slope-zero field, the prescribed neighbourhood and the hypotheses for the chosen twists all enter that comparison.
