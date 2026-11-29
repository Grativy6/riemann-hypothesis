# The cubic source in the actual Selmer datum

Take $E=\mathbb Q(\sqrt{-7})$ and let $\theta$ be the character obtained by permuting the three roots of $T^3-5T-5$ over $E$. Its image has order three. Earlier work constructed this character over $R=\mathbb Z_{17}[\xi]$, where $\xi^2+\xi+1=0$. It established on the named field that complex conjugation inverts $\theta$, the character is unramified away from 5, inertia above 5 acts nontrivially, and its entire decomposition group over 17 acts trivially. The remaining source condition was the idelic witness for the project's `IsFromU1`. [Earlier field and local results](../selmer-bounding-ideal/field-certificate.md) · [The witness in Lean](CubicSource.lean)

## Constructing the missing idele character

Write $v$ for the unique place above 5. For a finite idele $a$, write $\Theta(a)=\theta(\mathrm{Art}_E(a))$, using the locally constant character induced on the topological abelianization. Set $\eta(a)=\Theta(a)^2$. Principal ideles are killed by Artin reciprocity since $E$ is totally imaginary. Components over 17 are killed by the splitting result. At the other finite places away from $v$, units are killed by unramifiedness.

At $v$, the local residue characteristic is 5. The integer 3 is a unit there, as a prime ideal containing 3 and 5 would contain $3+3-5=1$. Every principal unit is a cube in this completion. A cubic character therefore kills it. Taking the product of local factors gives the required global condition. For general commutative targets the proof tests the values with all characters into $\mathbb Q/\mathbb Z$. This only uses that those characters distinguish elements. [Principal units at five](FiveUnits.lean) · [Global product and descent](OddDescent.lean)

Complex conjugation sends $\Theta(a)$ to its inverse. It follows that
$$
\eta(a/\bar a)=\Theta(a)^4=\Theta(a).
$$
The exponent 4 is doing measurable work: $4\equiv1\bmod3$. For any character of exponent $2d+1$ the same construction uses the $(d+1)$st power. On the two-element group with identity involution a nontrivial character is also its own inverse, but every difference $x-\bar x$ is zero. There the descent equation cannot recover the nontrivial character. [Odd-exponent theorem](OddDescent.lean) · [Even-order counterexample](GlobalBoundary.lean)

## Normalizing once, before choosing coefficients

Choose an inertia element at $v$ on which $\theta$ is nonidentity. Its value is $\xi$ or $\xi^2$. In the second case square the element to obtain value $\xi$. Fix that element $\gamma$ once. Both normalizing factors are units since
$$
(\xi-1)(\xi^2-1)=3.
$$
This gives the specified character, its idelic witness and the normalizing inertia element at the same prime. [Joint source and normalizer](CubicSource.lean)

Let $O$ be a coefficient ring in the maintained proof and $z\in O$ a nonidentity cube root of unity. The presentation of $R$ gives a map $e:R\to O$ sending $\xi$ to $z$. Its character kernel remains exact. If a nonidentity value $t$ mapped to one, the identity $t^2+t+1=0$ would give $3=0$ in $O$, which has characteristic zero. Thus $e(\theta(g))=1$ exactly when $g$ fixes all three roots. Both choices for the primitive root give the same kernel. [The ring map and kernel](NamedDatum.lean)

The resulting rank-one representation is the scalar line of $e\circ\theta$. Its allowed places are $v$ and the places above 17. Its local submodule above 17 is zero. This contains the local coboundaries because the representation is trivial on the whole decomposition group there. The normalizing scalar is $z$ and the project's baseline $\beta$ is zero. For the global term the earlier proof supplies a cyclotomic reading 2 at a prime over 2 and compares the two conjugate scalars. Finally the project's coefficient rings contain a primitive cube root in a sufficiently large residue field. One such ring meets the actual level-two slope condition and $0+1<2$. This gives an unconditional existence theorem for the full named `SelmerDatum` with `IsTorsionLevel … 2`. [Exact theorem and construction](NamedDatum.lean) · [Previously established rank-one terms](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/CubicDatum.lean)

The conclusion identifies the roots, the character, the place, the normalizer and the actual datum. The outstanding formal calculation is the global ray quotient with its particular unit and Frobenius readings at 2,869,771 and 12,622,943. The earlier paper gives those rows and the length they imply at every point. [Pencil calculation](../selmer-bounding-ideal/critical-layer.md)

The cubic root field has class number one. Two quadratic norms and one cubic norm then suffice on paper to eliminate the 17-primary part of the splitting-field class group. [The shorter class-group argument](class-group.md)
