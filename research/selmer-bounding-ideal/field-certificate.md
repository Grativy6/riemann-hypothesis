# The cubic character and three generators of small prime ideals

Let $E=\mathbb Q(\sqrt{-7})$, $f(T)=T^3-5T-5$, and $F$ its splitting field over $\mathbb Q$. Previously this example only needed the bound $h_F\le9$. In fact **$h_F=1$**. The argument below exhibits a generator of norm 7, one of norm 8 and one of norm 9. The discriminant estimate uses six explicit integral elements. [Earlier class-number bound](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/cubic-line.md)

## Which field and which character

The cubic is irreducible over $\mathbb Q$ by reduction modulo 2. Its discriminant is $-175=-7\cdot5^2$. Consequently its Galois group over $\mathbb Q$ is $S_3$ and its quadratic subfield is $E$. The cubic is still irreducible over $E$, since a root of rational degree three cannot belong to a quadratic extension. Over $E$ its discriminant is a square and its Galois group is the cyclic group of order three. The Lean construction restricts the actual absolute Galois group $G_E$ to those three roots and identifies its finite quotient with the cubic roots of unity in the constructed 17-adic source ring. The resulting character is locally constant, takes a primitive cube root as a value, and has kernel exactly the automorphisms fixing every root. [Explicit character and kernel](SplittingCharacter.lean) · [Tau Ceti’s cubic discriminant criterion](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/FieldTheory/GaloisGroups/Cubic.lean) · [Database record for the cubic subfield](https://www.lmfdb.org/NumberField/3.1.175.1)

The character is unramified away from 5. Here is an elementary way to see the point at 7 at the same time as all the others. In a valuation ring of the algebraic closure every root is integral. If a nontrivial cubic automorphism acted by inertia, it would cycle through all three roots while preserving each residue. If the three residues all equal $a$, Viète gives $3a=0$ and $3a^2=-5$. Hence $5=0$ in the residue field. Away from 5 this is impossible.

At 17 the full decomposition group acts trivially. For $\omega=(1+\sqrt{-7})/2$,
$$ f(T)=(T+3)(T-1-\omega)(T-2+\omega)-17. $$
At a root over 17, the product of the three factors is 17, so the root lies in the open residue ball of one of the three elements $-3,1+\omega,2-\omega$ of $E$. Every decomposition element fixes that base element and preserves its residue ball. The preceding transitivity and Viète argument applies again. [Both local assertions on the actual roots](LocalSplitting.lean)

The unique prime of $E$ above 5 does have nontrivial inertia. Otherwise the character would give an everywhere-unramified abelian cubic extension of the imaginary quadratic field $E$, whose class number is one. This contradicts its primitive cubic value. Complex conjugation permutes the three roots as a nonidentity involution, since it negates the square root of their discriminant. A transposition inverts each three-cycle. Thus $\theta(\bar g)=\theta(g)^{-1}$, where $\bar g$ denotes conjugation by complex conjugation. Both assertions use the actual character. [Inertia at five and the base class number](AtFive.lean) · [Action of conjugation on the cubic character](CubicConjugation.lean)

## A generator of norm seven

Choose a root $r$, write $s=\sqrt{-7}$, and set
$$ \eta=\frac{s}{2r+3}=\frac{s(4r^2-6r-11)}7. $$
The equality follows from $(2r+3)(4r^2-6r-11)=7$. Using $r^3=5r+5$ also gives
$$\eta^2(r+1)=r-3,\qquad r=\frac{\eta^4-10\eta^2+41}{16}.$$
In particular $\eta$ satisfies
$$ \eta^6-11\eta^4+67\eta^2+7=0 .$$
It is integral. Its field contains $r$ and $s=(2r+3)\eta$. The compositum $\mathbb Q(r,s)$ has degree six, by the coprime degrees three and two, and equals the splitting field. Thus the displayed sextic is its minimal polynomial and the absolute norm of $\eta$ is **7**. The other two generators are $\omega$ and $r+2$. Their norms in $E$ and $\mathbb Q(r)$ are 2 and $-f(-2)=3$. Their absolute norms in $F$ are **8** and **9**. [The sextic, integrality and recovery of the cubic root](SexticArithmetic.lean) · [Exact multiplication and norms](field_basis.py)

## A discriminant estimate from an integral frame

The compositum has rational basis $1,r,r^2,\omega,\omega r,\omega r^2$. Its trace-form discriminant is $(-175)^2(-7)^3=-10504375$, by multiplying traces in the two disjoint fields. Replace the last element by $\eta-\omega r^2$. In the original basis the coefficient of $\omega r^2$ in $\eta$ is $8/7$, so the replacement gives a change-of-basis determinant of $1/7$. All six new elements are integral. Their trace Gram matrix is
$$
\begin{pmatrix}
6&0&20&3&0&-10\\
0&20&30&0&10&-15\\
20&30&100&10&15&-50\\
3&0&10&-9&0&23\\
0&10&15&0&-30&45\\
-10&-15&-50&23&45&-128
\end{pmatrix}.
$$
Its determinant is $-214375$. The absolute discriminant of the ring of integers is at most 214375 because its integral lattice contains the displayed frame. This argument requires only an inclusion of lattices. The program multiplies in the two relations $r^3=5r+5$ and $\omega^2=\omega-2$, and obtains all matrix entries and norms by exact rational arithmetic. [Arithmetic replay](field_basis.py) · [Discriminant bound from an integral rational basis](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/NumberTheory/EffectiveBounds/Discriminant/Basic.lean)

## Every ideal class is represented

The field is totally complex of degree six. By Minkowski’s theorem every ideal class has an integral representative of norm at most $(4/\pi)^3(6!/6^6)\sqrt{214375}<17$. Replacing $\pi$ by 3 and the square root by 464 already gives the strict inequality. [Milne, *Algebraic Number Theory*, Theorem 4.3](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=72)

Over 2 and 11 the cubic has no root modulo the rational prime. A residue field of a prime ideal of $F$ contains a root, and so has degree at least three there. Over 3, 5 and 13 the residue contains a square root of $-7$, a nonsquare at those rational primes. The corresponding residue degrees are at least two. Over 7 each prime ideal has norm at least 7. These statements imply that every proper integral ideal has norm at least 7. Every nonunit ideal of norm below 17 must itself be prime, and its rational prime must be 2, 3 or 7. [Finite residue checks](field_basis.py)

The principal ideals of $\omega,r+2,\eta$ have norms 8, 9 and 7. Each is prime since a product of two proper ideals would have norm at least 49. In a Galois extension all primes over the same rational prime are conjugate. Every possible prime in a Minkowski representative is therefore a conjugate of a principal ideal. This proves $h_F=1$. The explicit integral field arithmetic and global ideal argument are a pencil proof. The Galois character and local results linked above are separately formalized.
