# What remains after dividing by the prime

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

The previous chapter determined the characters on units. It also showed why this leaves a separate question about a uniformiser. At one auxiliary place the valuation character reads zero on every unit and one on the uniformiser. Here we use six principal elements to force the missing global values. The result retains the full modulus 289. [Unit-only boundary](../two-prime-ray-characters/UniformizerBoundary.lean) · [Try the first and second root digits](second-digit.html)

## What is being read

Write $F$ for the splitting field of $r^3-5r-5=0$ and fix one of its three roots $r$. The two rational primes are $q_1=2869771$ and $q_2=12622943$. Each has six degree-one places in $F$. For a fixed residue root $R_h$ there are two places at which $r$ reduces to $R_h$, one from each cyclic order. Put the rational number $q_s$ at those two places and 1 at every other place. This tuple is a finite idele, denoted $D_{s,h}$. At each of its two selected places the rational prime itself has order one. [The actual twelve places](../two-prime-ray-characters/SplitPlaces.lean) · [Marked components](ClearedIdeles.lean) · [Order one](FrobeniusSign.lean)

A character from our previous family is specified by two coordinates $Z,W$ at the first prime. At the second its coordinates are $257Z+51W$ and $95Z+254W$. These formulas and the ones below hold over any commutative ring receiving $\mathbb Z/289$ and containing $\xi$ with $\xi^2+\xi+1=0$. The chosen character values are written additively. [Character family and scope](../two-prime-ray-characters/TwoFreeReadings.lean)

## A pencil example where a missing digit changes the answer

At the first prime take $R=67903$ and $\alpha(r)=51-34r+26r^2$. At this residue root $\alpha$ is divisible by $q=2869771$. Substituting the integer $R$ and dividing by $q$ gives a residue of **41,773**. Its local logarithm is **43 modulo 289**.

The root of the cubic in $\mathbb Z_q$ has second digit determined by the equation it satisfies. Write it modulo $q^2$ as $R+qh$. Since $f'(R)$ is a unit, expanding $f(R+qh)$ gives $h=-[f(R)/q]/f'(R)\bmod q$. Here $h=1167632$ and $R+qh=3350836520175$. After division, the unit residue is

$$
\frac{\alpha(R+qh)}q
 \equiv \frac{\alpha(R)}q + h(-34+52R)
 \equiv 41773+1186348
 \equiv 1228121 \pmod q.
$$

Its logarithm is **96 modulo 289**. The two numerator residues were both zero. Substituting 43 where the calculation needs 96 changes the final coefficient pair from $(185,57)$ to $(238,57)$. Even after reduction modulo 17 the first coefficients differ, 15 versus 0. This is an explicit failure of dropping the second digit before division. The earlier mod-17 calculation used the lift. [Exact finite control](PrincipalData.lean) · [Original lift table](../selmer-length-at-seventeen/FrobeniusRows.lean)

For the actual $q$-adic root $z$ and computed lift $a$, the factorization
$$f(z)-f(a)=(z-a)(z^2+za+a^2-5)$$
shows why two digits suffice. The last factor reduces to the nonzero $f'(R)$. Since $q^2$ divides $f(a)$ and $f(z)=0$, it divides $z-a$. Replacing $a$ by $z$ therefore preserves the numerator modulo $q^2$, and hence the unit part modulo $q$ even after the one division. [Proof for both primes and every root](SecondDigit.lean)

## Why the principal element supplies a global equation

For each marked pair use the listed polynomial $\alpha=a+br+cr^2$. The table gives its norm in the cubic root field.

| Rational prime | Root index | $(a,b,c)$ | Cubic norm |
| ---: | ---: | --- | ---: |
| 2,869,771 | 0 | $(51,-34,26)$ | $q_1$ |
| 2,869,771 | 1 | $(-276,-126,59)$ | $-q_1$ |
| 2,869,771 | 2 | $(164,-102,11)$ | $-q_1$ |
| 12,622,943 | 0 | $(-283,-4,111)$ | $q_2$ |
| 12,622,943 | 1 | $(247,115,23)$ | $q_2$ |
| 12,622,943 | 2 | $(-272,-88,1)$ | $-q_2$ |

In the basis $1,r,r^2$, multiplication by $\alpha$ has integer entries. Multiplying by the first adjugate column gives its determinant. Adjusting the sign therefore produces an explicit integral element $\beta$ satisfying $\alpha\beta=q_s$. Away from $q_s$ this makes $\alpha$ a unit. At the six places over $q_s$, the root evaluations identify exactly the two where division by $q_s$ is needed. The resulting quotient is a unit there. The integral maps between the actual completions transport this assertion back from the $q$-adic roots to the named field. [Integral product](PrincipalElements.lean) · [Transport of units](UnitTransport.lean)

Write $[\alpha]$ for the diagonal principal idele. Then $V_{s,h}=[\alpha]/D_{s,h}$ is a unit at **every** finite place. The global Artin map kills $[\alpha]$, since $F$ is totally complex. Thus the Artin symbol of $V_{s,h}$ is the inverse of the Artin symbol of $D_{s,h}$. Our global character agrees with the prescribed local readings on $V_{s,h}$. Its reading on $D_{s,h}$ is consequently the *negative* of the sum of those local readings. This step supplies an extra equation exactly where the unit-only criterion stopped. [Everywhere-unit proof and local evaluation](ClearedIdeles.lean) · [The signed global equation](UniformizerRows.lean)

## The six answers modulo 289

For any one principal element let the three unit-part logarithms at the first prime be $a,b,c$ and at the second $d,e,f$. They use the same positive and negative cyclic orders as the two-prime unit calculation. The raw weighted sum on $V_{s,h}$ is
$$
(a-c)Z+(b-c)W+(d-f)(257Z+51W)+(e-f)(95Z+254W).
$$
Negate it to read $D_{s,h}$.

| Marked pair | Logs at $q_1$ | Logs at $q_2$ | Coefficients on $D_{s,h}$ mod 289 | Reduction mod 17 |
| --- | --- | --- | --- | --- |
| $q_1$, root 0 | 96, 157, 36 | 143, 186, 42 | **185, 57** | 15, 6 |
| $q_1$, root 1 | 6, 140, 143 | 23, 207, 141 | **206, 239** | 2, 1 |
| $q_1$, root 2 | 239, 263, 76 | 146, 75, 150 | **187, 282** | 0, 10 |
| $q_2$, root 0 | 8, 234, 38 | 116, 194, 268 | **173, 53** | 3, 2 |
| $q_2$, root 1 | 78, 126, 76 | 118, 44, 127 | **81, 105** | 13, 3 |
| $q_2$, root 2 | 90, 245, 234 | 173, 146, 259 | **35, 131** | 1, 12 |

For example, at the first marked pair, the two raw coefficient pairs before substitution are $(60,121)$ and $(101,144)$. The coefficients of the negative sum are $-(60+101\cdot257+144\cdot95)\equiv185$ and $-(121+101\cdot51+144\cdot254)\equiv57$ modulo 289. Within each prime the three displayed rows add to zero. [All 36 unit digits](PrincipalData.lean) · [The global character on the marked ideles](UniformizerRows.lean) · [Independent integer replay](principal_checks.py)

## Which Frobenius gets which sign?

There are two separate inversions in this calculation. Dividing the principal idele by the marked idele gives the minus sign used to obtain the fourth column. The community project normalizes local reciprocity so that a positive-order uniformiser maps to the **inverse** class of an arithmetic Frobenius lift. For the two lifts selected by $q_s$ at the marked places, the sum of their arithmetic character values is therefore the negative of that column. The first arithmetic pair is $(104,232)$ modulo 289. The existence statement specifies the lifts by their local symbols. At a ramified character, a different lift in the same residue Frobenius coset can differ by inertia. [Exact Frobenius statement](FrobeniusSign.lean) · [Community reciprocity convention](https://github.com/leanprover-community/riemann-hypothesis/blob/b05b74e89aaa29dd3f0b509bb34b0677503fcc90/src/Lib/ClassField/Local/ArtinMap.lean)

Chris Pang's question about the residue left behind by a projection led to the comparison before and after division. The polynomial generators and the earlier mod-17 arithmetic come from the preceding project chapters. The step established here links the retained digit to the full mod-289 values of an actual global character.

## Unresolved

Each row is the sum on two marked local positions. Extracting individual positive- and negative-orbit values requires one more relation that separates those positions. The resulting readings must also be connected to the normalized Selmer cocycle over the quadratic base.
