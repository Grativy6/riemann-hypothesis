# The cubic class group and the part needed at seventeen

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

The rank-one example uses the splitting field $F$ of $f(T)=T^3-5T-5$. Its ray-class calculation needs the absence of ideal classes of order 17. An earlier pencil proof shows the full class number of $F$ is one by working in degree six. There is a shorter route to the part the arithmetic uses. It goes through the cubic root field $K=\mathbb Q(r)$ and the quadratic field $E=\mathbb Q(\sqrt{-7})$. [Earlier sextic proof](../selmer-bounding-ideal/field-certificate.md)

## The cubic field has class number one

Its power basis $1,r,r^2$ consists of algebraic integers and has discriminant $-175$, so $|\mathrm{disc}(K)|\le175$. A cubic field has at most one conjugate pair of complex embeddings. Every ideal class therefore has an integral representative of norm below four by Minkowski's bound. In the bound one can use $\pi>3$ and $\sqrt{175}<27/2$ to get the strict upper estimate $(4/3)(6/27)(27/2)=4$. Also $\mathrm N_{K/\mathbb Q}(r+2)=-f(-2)=3$. These computations use the actual root field and its ring of integers. [Discriminant, norm and bound](CubicClassBase.lean)

An ideal of norm 2 would give a quotient field with two elements. The image of $r$ must still be a root of $f$, which is impossible at both residues modulo 2. An ideal of norm 3 also sends $r$ to a root. Modulo 3 the only root is 1. Consequently the ideal contains $r+2$. Since $(r+2)$ has norm 3 already, the inclusion is equality. An ideal of norm 1 is the unit ideal. Every possible Minkowski representative is thus principal. The residue argument uses the image of one integral element and works without identifying the full ring of integers with the power-basis order. [Class number one on the actual cubic field](CubicClassGroup.lean)

## The three norm relations

The rational splitting group is $S_3$. Choose two distinct transpositions $s,t$, and put $r_0=st$. Each of their fixed fields is a conjugate of the cubic root field, so both have class number one. The fixed field of $r_0$ is $E$, whose class number is also one. [Galois groups](../selmer-bounding-ideal/SplittingCharacter.lean) · [Quadratic class number](../selmer-bounding-ideal/AtFive.lean)

For an ideal class $a$ of $F$, the norm to the field fixed by $s$ is principal. Extending the norm back to $F$ gives the class $a\,s(a)$, hence $s(a)=a^{-1}$. The same reasoning gives $t(a)=a^{-1}$. The rotation $st$ therefore fixes $a$. Extending the norm from the quadratic field gives
$$a\,r_0(a)\,r_0^2(a)=a^3=1.$$
A class of 17-power order that is also killed by 3 must be trivial. This proves the required statement about the 17-part on paper. These norm relations alone allow 3-torsion. The earlier degree-six proof handles that additional question. [Product of conjugate ideals](RelativeNormClass.lean) · [The prime-to-three calculation](NormTransfers.lean) · [Tau Ceti's ideal norm identity](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/RingTheory/Ideal/Norm/Galois.lean#L96)

The new Lean files establish the cubic class number, the product-of-conjugates assertion over a principal base, and the abstract implication from the three norm relations. Applying those relations to the three specific fixed fields inside $F$ remains to be assembled in Lean. The unit and uniformizer readings of the explicit two-prime ray quotient remain a further obligation. [Named level-two datum](named-cubic.md)
