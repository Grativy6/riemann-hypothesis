# Five unit tests in the splitting field of a cubic

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

Take the two rational primes 2,869,771 and 12,622,943. At every place above either prime, choose a multiplicative reading into a discrete abelian group killed by a fixed power of 17. When can all the readings come from one global character? In the splitting field of $T^3-5T-5$, five unit tests suffice. Every passing choice has exactly one extension with the specified restriction. The five units form a fundamental system. The argument below explains why their number is five and why a second extension cannot hide between the measurements. [Exact statement](FiveTests.lean) · [Interactive example](three-steps.html)

The five tests can now be named. For roots $r_0,r_1,r_2$ take $r_0+1,r_1+1,r_0+3,r_1+3,r_2+3$. At 137, five ways of reading these units give a matrix with determinant 3 modulo 17. They span the entire group modulo seventeenth powers, and repeated lifting works at each finite 17-power precision. [The five explicit units and their residue table](five-explicit-units.md) · [The exact five-test theorem](FiveExplicitTests.lean)

## Three norms on the same field

Write $E=\mathbb Q(\sqrt{-7})$, $f(T)=T^3-5T-5$, and let $F$ be the field obtained by adjoining all three roots to $E$ inside the fixed algebraic closure. The rational splitting field maps onto this very field. Both have degree six over $\mathbb Q$. Its rational Galois group permutes the three roots faithfully and acts as all of $S_3$. The subgroup over $E$ consists of the three rotations. The kernel of the cubic character from the preceding chapter fixes exactly $F$. This identifies the field in the norm calculation with the one in the question about characters. [Field and root action](SexticField.lean) · [Identification of the kernel](SexticNorms.lean) · [Earlier construction of the character](../selmer-bounding-ideal/SplittingCharacter.lean)

Choose a transposition $s$ of the roots and let $a$ be an ideal class of $F$. The root fixed by $s$ generates a copy of the cubic field $K$ over $\mathbb Q$. Its class number is one. Take a representative ideal of $a$, norm it down to $K$, and extend the resulting ideal back to $F$. On the one hand it is principal. On the other hand its class is $a\,s(a)$. Thus $s(a)=a^{-1}$ for **every** $a$. A second transposition $t$ does the same. Their product $\rho=st$ fixes $a$, since applying the inverse operation twice returns $a$. [Class number of the cubic field](../local-artin-readings/class-group.md) · [Conjugate ideal calculation](IdealOrbit.lean)

Now norm the same ideal to $E$, whose class number is also one. Extending back gives

$$
1=a\,\rho(a)\,\rho^2(a)=a^3.
$$

The argument works for every ideal class in $F$. Its class number is a power of three, including the possibility one. In particular its 17-primary part is trivial. All three norms took place in the field defining the character. The older direct Minkowski calculation reaches the full class number with extra arithmetic. [Three norms](SexticNorms.lean) · [The precise conclusion at 17](SeventeenDescent.lean) · [Direct class-number calculation](../selmer-bounding-ideal/field-certificate.md)

## Why taking three steps recovers one

An idele here is a tuple of local nonzero elements that are units at almost all finite places of $F$. Let $P$ be the diagonal copy of $F^\times$ in the finite ideles, and $V$ the ideles that are units outside a chosen set $S$. For every idele $x$, the preceding ideal-class calculation supplies $x^3=pv$ with $p\in P$ and $v\in V$.

Suppose $f$ is a locally constant reading on $V$ and $f=1$ on $P\cap V$. Try to extend it to a reading $\theta$ that kills $P$. Its value at $x$ must solve

$$
\theta(x)^3=f(v).
$$

Another decomposition $p'v'$ changes $v$ by an element of $P\cap V$, on which the reading is one. Cubing is bijective on a group killed by $17^n$, since $3$ has a multiplicative inverse modulo $17^n$. So the equation determines exactly one value. Multiplying decompositions shows that the values form a homomorphism. Its kernel contains the open kernel of $f$ in the open subgroup $V$, giving continuity. Global Artin reciprocity identifies it with a continuous character of the specified Galois kernel. Conversely, any such character takes the value one on principal ideles, giving back the compatibility test. The field is totally complex, so there are no real signs to impose. [Group argument](CubeExtension.lean) · [Ideles and global reciprocity](NamedRayCriterion.lean)

For a pencil example, use additive notation. On the multiples of three in $\mathbb Z/51$, read the element $3$ as $b\in\mathbb Z/17$. An extension must read $1$ as a solution of $3a=b\bmod17$. There is one solution $a=6b\bmod17$, because $3\cdot6=18$. At target modulus 3 the equation changes character. On the multiples of three in $\mathbb Z/9$, a reading $b=1$ has no extension, and $b=0$ has three. One small example tests both existence and uniqueness at the boundary. [Try every reading](three-steps.html) · [Exact finite enumeration](reading_counts.py)

## Why five tests suffice

Take $S$ to be all places of $F$ over 17. Multiply the chosen local readings over all places above the two rational primes in the question. Their supports are disjoint and avoid 17. On an idele supported at just one of the chosen places the product returns exactly that reading. The global test must therefore be applied to the product of the readings on each *diagonal* $S$-unit. A global $S$-unit is an element of $F^\times$ whose valuation is zero outside $S$. [Product over the actual places](PairRay.lean)

There are three places in $S$. Over 17 the quadratic field $E$ has one place because $-7$ is a nonsquare modulo 17. Modulo that prime the cubic factors as $(T+3)(T^2-3T+4)$. The quadratic factor has discriminant $-7$ and splits over the quadratic residue field. All three roots are distinct there, so the base place splits in the cubic extension $F/E$. On the infinite side $F$ has three complex pairs and no real embedding. Consequently the free rank of the $S$-unit group is

$$
0+3-1+3=5.
$$

The remaining units have finite order. A root of unity of order 17 would generate a subfield of rational degree 16 inside a field of degree six. Thus every finite-order unit has order prime to 17, and every permitted reading sends it to one. Evaluate the product on five fundamental units. Those five values determine it on the whole group, and the three-step calculation gives the extension. This proves sufficiency for arbitrary local readings of bounded 17-power exponent. [The five tests](FiveTests.lean) · [Fundamental system of $S$-units in Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/NumberTheory/NumberField/Units/SUnit/FundamentalSystem.lean)

Two particular tests can already be written down without choosing a basis. For each root $r$, multiplication and the equation $r^3=5r+5$ give

$$
(r+1)(r^2-r-4)=1,\qquad (r+3)(r^2-3r+4)=17.
$$

The first factor $r+1$ is a unit everywhere. The inverse of $r+3$ has possible denominators only over 17. Both therefore impose a necessary product relation on the actual local maps. [Two explicit families](TwoGlobalUnits.lean)

## What reaches the Selmer calculation

A normalized scalar cocycle on the group over $E$ restricts to an ordinary homomorphism on the cubic character's kernel. Vanishing on inertia at the allowed places in $F$ makes it everywhere unramified, and the class group has no 17-part to carry it. To return to the whole group, take the three representatives $1,\gamma,\gamma^2$ with nontrivial cubic character at $\gamma$. Normalization gives zero at $\gamma$ and the cocycle law gives zero at $\gamma^2$. Every group element differs from one of the three by an element of the kernel. This proves detection at all finite coefficient levels for the stated scalar Selmer module. [Restriction and return](NormalizedDetection.lean)

## Replaying the argument

From this directory run `python3 replay.py /path/to/riemann-hypothesis` using the checkout's Lean toolchain. The replay freshly compiles the 18 modules here and each earlier research module they import. It prints the axiom report for 65 named results and runs the finite examples. The two sibling research directories come with this commit. Three earlier cubic modules are obtained by their recorded hashes if needed. An offline copy of those three files can be passed as a second directory argument. The two source trees used for testing are the [research parent](https://github.com/Grativy6/riemann-hypothesis/tree/5ba82cb8ce2aebf6c423ca579b5383eba3e118bf) and the [community counting proposal](https://github.com/Grativy6/riemann-hypothesis/tree/708ca6b2b7337861c7acefef5741acc726756922). [Replay script](replay.py) · [Separate counting argument](counting-detecting-points.md)

Christopher Daniel Pang's PAL question about which distinctions a measurement carries motivated testing the restriction, the common field and the return map separately. The project supplies the class-field and Selmer definitions. The classical norm, class group, reciprocity and $S$-unit results retain their mathematical provenance in the imports and in the linked sources.

## Unresolved

The global 17-unit compatibility now has an explicit test on five root shifts. Cubic rotation reduces that list to two once the local readings are shown to respect it. The outstanding arithmetic is to establish that identity for the specific pair of chosen local log systems and match their uniformiser readings with the chosen Frobenius representatives. [Explicit reduction and hypotheses](five-explicit-units.md)
