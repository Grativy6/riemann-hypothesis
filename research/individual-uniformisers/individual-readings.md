# Which individual place carried the reading?

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

At the prime 2,869,771, one pair of places has total reading 185 when the two input coordinates are $Z=1,W=0$. The two contributions are $282+90\xi$ and $192+199\xi$. Their ordinary integer coefficients add to 474 and 289. Reducing modulo 289 gives 185 and 0. Here is how to recover both summands from the arithmetic of the field. [Individual Artin values](IndividualReadings.lean) · [All coefficients](NumericIndividual.lean) · [Move the offset](orbit-offset.html)

## What nine pairs can tell us

Fix one of the two primes. Its six places in the splitting field of $X^3-5X-5$ form two cyclic orbits of three. Label their unknown readings $P_0,P_1,P_2$ and $M_0,M_1,M_2$. Write a 3-by-3 table with entry $S_{ij}=P_i+M_j$. Adding the same $c$ to every row contribution and subtracting it from every column contribution preserves all nine entries. Conversely, two decompositions of this table differ in exactly this way. Compare each entry first with the entry in its own column in row zero, then with the entry in its own row in column zero. This part works in any abelian group. [Pair-sum argument](PairSumBoundary.lean)

How do we obtain the nine entries? The previous calculation supplied three principal cubic elements per rational prime. Each marks one positive and one negative place, where we divide by the rational prime to leave a local unit. Use each of the three roots in turn as the input to each cubic element. For indices $h,l$ modulo three the resulting marked places are $(+,h-l)$ and $(-,h+l)$. These are all nine pairs because two is invertible modulo three. Reindexing the six local logs gives
$$
 S_{h-l,h+l}=\xi^{-l} C_h,\qquad C_h=S_{hh}.
$$
The division uses a root known modulo the square of the prime. Conjugating the integral norm identity controls every unmarked place. [Rotated principal elements](RotatedGenerators.lean) · [The root digit needed for division](../principal-uniformisers/principal-readings.md)

## The measurement that fixes the offset

In the quadratic subfield take the integral root $\omega$ of $X^2-X+2$ singled out by the global ordering of the three cubic roots. Its conjugate is $1-\omega$. For a rational prime $q$ in the table below put $\pi=a+b\omega$. Multiplication by its conjugate gives $\pi\bar\pi=a^2+ab+2b^2=q$.

| $q$ | $a$ | $b$ | Residue of $\omega$ at a positive place |
| ---: | ---: | ---: | ---: |
| 2,869,771 | 1,361 | 450 | 261,465 |
| 12,622,943 | 1,713 | 1,814 | 3,124,421 |

In each row, $a+b\omega$ vanishes modulo $q$ at exactly the three positive places. The conjugate is a unit there, so the residue of $\pi/q$ is the inverse residue of $\bar\pi$. At the negative places $\pi$ itself is a unit. Away from $q$, the product identity makes both factors units. This identifies an actual principal element with the desired pattern of valuations. [Orientation and norms](QuadraticGenerator.lean) · [Local units](QuadraticUnits.lean) · [Global product relation](MarkedBlocks.lean)

The normalized local residue is constant within each orbit, including at the other auxiliary prime. The three weights on an orbit sum to $1+\xi+\xi^2=0$. Hence all the normalized unit contributions cancel. A principal idele has trivial Artin symbol, which leaves the equation
$$
 P_0+P_1+P_2=0.
$$
Moving the hidden offset by $c$ changes this sum by $3c$. Since $3\cdot193=579=1+2\cdot289$, a nonzero shift is detected in every coefficient ring receiving $\mathbb Z/289$. In characteristic three a constant shift of one still preserves the sum. [Quadratic sum proof](QuadraticSums.lean) · [Characteristic-three control](NumericIndividual.lean)

## Read a column by hand

Add the three entries of column $j$. The $P$'s sum to zero, leaving three copies of $M_j$. Thus $M_j=193\sum_i S_{ij}$, and $P_i=S_{ij}-M_j$. For $Z=1,W=0$ at the first prime, column zero reads $185,\ 102+102\xi,\ 206\xi$. Its sum is $287+19\xi$ modulo 289. Multiplying by 193 gives $192+199\xi$. Subtracting from 185 gives $282+90\xi$. Anyone with those three entries can do the division. The quadratic norm calculation supplied the reason it works.

For both primes at once, fix a commutative ring receiving $\mathbb Z/289$ and an element $\xi$ satisfying $\xi^2+\xi+1=0$. Write $Z=t_++t_-$ and $W=\xi t_++\xi^2t_-$ for the first prime's local character coordinates. The earlier two-prime calculation gives the compatibility condition at the second prime and existence on that graph. The three diagonal values $C_h$ have coefficient rows $(185,57),(206,239),(187,282)$ at the first prime and $(173,53),(81,105),(35,131)$ at the second. Each triple sums to zero modulo 289. [Two-prime coordinates](../two-prime-ray-characters/README.md) · [Diagonal rows](../principal-uniformisers/UniformizerRows.lean)

The unique decomposition has $P_j=\xi^jP_0$, $M_j=\xi^{-j}M_0$. To see it, solve $C_0=P_0+M_0$ and $C_1=\xi P_0+\xi^2 M_0$. The rotated sequences have the prescribed third diagonal because both diagonal triples sum to zero. They satisfy all the rotated equations and the separate positive sum, so uniqueness identifies them with the actual readings. Since $(\xi^2-\xi)^2=-3$ and $-3\cdot96=1\pmod{289}$, the inverse of $\xi^2-\xi$ is $96(\xi^2-\xi)$. Substitution gives the following coefficient table. [Uniqueness of the rotation](IndividualAlgebra.lean) · [Coefficient identities](NumericIndividual.lean)

| Prime | First position | Coefficient of $Z$ | Coefficient of $W$ |
| ---: | :--- | ---: | ---: |
| 2,869,771 | $P_0$ | $282+90\xi$ | $132+207\xi$ |
| 2,869,771 | $M_0$ | $192+199\xi$ | $214+82\xi$ |
| 12,622,943 | $P_0$ | $127+81\xi$ | $79+105\xi$ |
| 12,622,943 | $M_0$ | $46+208\xi$ | $263+184\xi$ |

## Which Frobenius receives the sign?

These are readings on ideles with a positive-order rational uniformiser at one labelled place. With the release's reciprocity convention its Artin symbol is the class of the inverse of a locally chosen arithmetic Frobenius. Each matched arithmetic lift therefore has the negative of the table value. The local matching condition identifies which abelian class is being evaluated. [Matched representatives and arithmetic lifts](IndividualReadings.lean)

The global character can be stated as an abstract group homomorphism with the specified reading on **every representative** of every allowed unit-idele class. In particular it kills the closed commutator, by evaluating the identity idele. Cubing clears the ideal class obstruction in this field and is injective in a target killed by a power of 17. Hence there is at most one such abstract character. The continuous extension already constructed from the principal relations agrees with it, so continuity for the discrete target follows. [Algebraic agreement](AlgebraicAgreement.lean) · [Sextic descent](../sextic-ray-descent/README.md)

## Provenance and unresolved work

Chris Pang's PAL question was what a combined reading lets the next step use. Checking a common shift supplied a concrete ambiguity, and insisting on its origin led to the quadratic principal element. The field, class-field conventions and Selmer definitions come from the community development. The coefficient calculation concerns the named two-prime example. [Independent integer replay](orbit_offsets.py) · [Earlier Selmer bound](../selmer-bounding-ideal/README.md)

The character is defined on the subgroup fixing the sextic field. Returning its twelve values to a normalized cocycle over the quadratic base still requires the conjugation law and the specified local Selmer conditions.
