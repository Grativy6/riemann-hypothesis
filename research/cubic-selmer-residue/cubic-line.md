# A cubic line at 17 and its class-number test

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

The coefficient prime is 17. Let $E=\mathbb Q(\sqrt{-7})$, let $F$ be the splitting field of $f(X)=X^3-5X-5$, and put $\mathcal O=\mathbb Z_{17}[\xi]$ for a primitive cube root $\xi$ in the chosen algebraic closure of $\mathbb Q_{17}$. Because $X^2+X+1$ is separable and irreducible modulo 17, $\mathcal O$ is the unramified quadratic integer ring and its residue field is $k=\mathbb F_{289}$. Fix an identification $\theta:\mathrm{Gal}(F/E)\simeq\langle\xi\rangle$ and inflate it to $G_E$. This specifies the representation independently of the auxiliary primes at which we test it.

## Where the representation lives

Eisenstein at 5 gives irreducibility of $f$ over $\mathbb Q$. Its discriminant is $-4(-5)^3-27(-5)^2=-175=25(-7)$. Its Galois group is therefore $S_3$, and its quadratic subfield is $E$. The alternating subgroup supplies the cubic line. Complex conjugation acts on $C_3$ by inversion. The extension $F/\mathbb Q$ can ramify only at 5 and 7, the prime factors of the polynomial discriminant. Both primes are tame in this Galois extension of degree six. [Polynomial calculations](FrobeniusNumbers.lean) · [Cubic subfield record](https://www.lmfdb.org/NumberField/3.1.175.1)

At 5 the cubic root generates a totally ramified cubic local extension by Eisenstein. Tame inertia in $S_3$ is cyclic, so its order is three. At 7 the quadratic subfield is ramified. The cyclic inertia group in $S_3$ therefore has even order and must have order two. It follows that $F/E$ ramifies only above 5. The rational primes 5 and 17 are both inert in $E$. At 17 Frobenius in $S_3$ is odd, hence a transposition. The Frobenius of the degree-two place of $E$ is its square and is the identity. Thus the local restriction of $\theta$ at 17 is trivial.

Let $S_0$ consist of the places above 5 and 17, and choose $\gamma$ in inertia above 5 with $\theta(\gamma)=\xi$. At the place above 17 choose the zero subspace as the local condition. The local coboundaries there are zero since the representation is trivial. The normalization requires $c(\gamma)=0$. On finite ideles, $\eta(s)=\theta(\mathrm{Art}_E(s))^2$ is trivial on principal ideles, on units at unramified places, on all components above 17, and on principal units above 5. Anticyclotomicity gives $\eta(s/\bar s)=\theta(\mathrm{Art}_E(s))^4=\theta(\mathrm{Art}_E(s))$. These are the required idele conditions on the cubic source. [Project definition of the idele condition](https://github.com/leanprover-community/riemann-hypothesis/blob/935a3653f54063a1be5a4694b5cc11fc4a2193d8/src/Lib/GaloisRep/Main/SelmerModules.lean) · [Local and global reciprocity, Milne, *Class Field Theory*, Chapters I and V](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## The baseline

Both $\xi-1$ and $\xi^2-1$ are units because $(\xi-1)(\xi^2-1)=3$. This supplies the normalizing determinant and gives zero first-prime valuation. A quadratic sign would have $\xi^2-1=0$ and fail that condition.

For the place over 5, restrict a local cocycle with $17$-primary coefficients to the local kernel of $\theta$. Its restriction is an additive character. The residue field of the totally ramified cubic extension there is $\mathbb F_{25}$. Its multiplicative group has order 24, and principal units form a pro-5 group. Both have zero image in the finite additive 17-group. The character therefore factors through the normalized valuation. Every automorphism of the local field preserves that valuation, whereas conjugating by a cubic inertia generator scales the character by $\xi$. Since $\xi-1$ is a unit, the character is zero. On the remaining cubic quotient every cocycle is a coboundary, by averaging over its three elements. This gives local excess zero at every finite precision. [Rank-one local argument in Lean](RankOneLocal.lean)

The prime 2 splits in $E$ since $-7\equiv1\bmod8$. At a place of norm 2, choose arithmetic Frobenius. Its cyclotomic reading at 17 is 2. For the conjugate-dual comparison, the two scalars differ by $\theta(g)-2\theta(g)=-\theta(g)$, a unit. Hence the global congruence term also vanishes. The sum defining $\beta$ is zero. The coefficient ring has valuation $v_{\mathcal O}(17^2)=2$, residue cardinality 289 and rank one, so the strict cardinal inequality at level two reads $2\cdot 1\cdot 2+1<289$. The other level inequality follows from $\beta=0$. [Construction and baseline](CubicDatum.lean) · [A rank-one datum and both torsion-level inequalities over this quadratic field](CubicExistence.lean)

## Counting enough ideals

For a tame Galois field of degree $6$ the exponent of a ramified prime $p$ in the absolute discriminant is $6(1-1/e_p)$. Here that gives
$$ |D_F|=5^4\,7^3=214375. $$
The field has three complex places. Minkowski’s bound gives an integral representative of each ideal class with norm at most
$$ \left(\frac4\pi\right)^3\frac{6!}{6^6}\sqrt{214375}<17. $$
For the strict inequality one can replace $\pi$ by 3 and the square root by 464. [Minkowski’s theorem, Milne, *Algebraic Number Theory*, Theorem 4.3](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=72) · [Exact inequality](CubicRemainders.lean)

| Rational prime | Possible prime ideals of norm at most 16 |
| --- | --- |
| 2 | The cubic is irreducible mod 2. Frobenius is a 3-cycle, giving two primes of norm 8. |
| 3 | Inert in $E$. At most three primes in $F$ have norm 9. |
| 5 | Inert in $E$, so the norm is at least 25. |
| 7 | Ramification index two. At most three primes have norm 7. |
| 11 | The cubic has no residue root. Its Frobenius is a 3-cycle and the norm is $11^3$. |
| 13 | Inert in $E$, so the norm is at least 169. |

The smallest possible prime-ideal norm in the table is 7. A product of two proper integral ideals has norm at least 49. The unit ideal and at most eight prime ideals therefore cover every ideal class. In particular $h_F\le9$ and $17\nmid h_F$. This upper bound is sufficient for the argument. [Small-prime tests](FrobeniusNumbers.lean) · [Integer replay](finite_data.py)

## How a Frobenius reading excludes ramification

For an auxiliary place $v$ of residue cardinality $q$ away from 17, the cubic representation is unramified. Let $\phi$ be arithmetic Frobenius and let $t$ lie in inertia. A cocycle on the unramified line restricts there to an additive character. Conjugation by $\phi$ multiplies its values by $\bar\theta(\phi)$. On the tame quotient the same conjugation raises inertia to its $q$th power, which multiplies an additive value by $q$. The wild residue-characteristic group contributes zero. Thus
$$ (\bar\theta(\phi)-q)c(t)=0. $$
If the coefficient is nonzero in $k$, the new place contributes no inertia values. If it is zero, the local equation alone decides nothing further. [Frobenius identity](FrobeniusRead.lean) · [Equality of Selmer modules after adding separated places](SupportFilter.lean)

Suppose the coefficient is nonzero at every newly allowed place and its conjugate. Restrict a normalized residual cocycle to $G_F=\ker\bar\theta$. This gives an additive character. Its inertia vanishes at the new places by the displayed equation, at 5 by the local calculation above, at 17 by the zero local condition, and elsewhere by the original ramification condition. It factors through the unramified abelian class group. Since $17\nmid h_F$, it vanishes on $G_F$. The cocycle descends to $C_3$ and is a coboundary there. At $\gamma$, normalization and the invertibility of $\bar\xi-1$ make that coboundary zero. [Unramified restriction](UnramifiedCover.lean) · [Proof with the fixed field of the actual character kernel](CanonicalField.lean) · [Hilbert class field, Milne, Chapter V §3](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=168)

The Lean existence theorem for the cubic datum uses the project's auxiliary-prime supplier and leaves its cubic ramification place unspecified. The calculation above picks the particular place over 5 and its splitting field. The identification of that pencil construction with an instance of the formal source, including the corresponding class-number computation, is the remaining formalization step. [Prime-by-prime comparison on this explicit field](two-prime-comparison.md)
