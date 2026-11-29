# Three points at seventeen

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

For one explicit two-prime example in the community proof's Selmer construction, we determine the length at **every point and every coefficient precision**. A proposed polynomial bounds that length everywhere exactly when it passes three divisibility tests in the original ring. A single test works over a cubic extension. The example starts with the same cubic character and the same primes as the [earlier calculation](../selmer-length-at-seventeen/README.md).

## The example you can teach

At precision two set $b=289$. Measure $P(0,0)$, $P(289,0)$ and $P(0,289)$. Each reading must be a multiple of $289^2=83{,}521$. Try $P(X,Y)=Y$. The first two readings are both zero and pass. The third is 289 and fails. The constant and the slopes along the two axes each get their own measurement. Terms of degree two or higher already carry two factors of $b$ at the three test points. [Try the board](three-point-board.html) · [Pencil argument](bounding-polynomials.md)

The three tests are minimal in the original ring at positive precision. Given *any* two proposed fixed points, draw an affine line through both with a unit coefficient on one of the axes. Its defining polynomial passes both tests with value zero while missing a required slope. Over a larger ring with independent coordinates $1,t,t^2$, evaluation at $(bt,bt^2)$ remembers the constant and both slopes in a single value modulo $b^2$. A fraction-field extension of degree three suffices and is the smallest degree possible for one fixed test. [The two-point counterexample](ThreePointBound.lean) · [Construction of the cubic ring](ConcreteTester.lean)

## The arithmetic behind the three tests

Use the field $E=\mathbb Q(\sqrt{-7})$, the cubic character obtained from the roots of $T^3-5T-5$, and the two prime norms $2{,}869{,}771$ and $12{,}622{,}943$. The coefficient ring is $R=\mathbb Z_{17}[\xi]$, $\xi^2+\xi+1=0$. Write $v=v_A$ for the integer-normalized valuation in a characteristic-zero discrete valuation ring $A$ over $R$, with $v(0)=\infty$. For this datum and every $M\ge0$ the raw module length at $(X,Y)$ is
$$
2\min\{v(X),v(Y),2v(17),Mv(17)\}.
$$
The calculation covers ordinary points, ramified coefficient extensions and point weights that become characters only after passing to the needed quotient. At every precision, with $b=17^{\min(M,2)}$, the ideal of bounding polynomials in $R[X,Y]$ is exactly $(b,X,Y)^2$. [All-precision argument](critical-layer.md) · [The universal polynomial ideal and its sharpness](bounding-polynomials.md)

One calculation explains why the length stops. At a particular point, the information from the first prime alone permits the residual line $Z=12W$ modulo 17. At the same point the second prime alone permits $Z=7W$. A reading that met both conditions would satisfy $5W=0$, hence $W=Z=0$. At arbitrary points and over larger residue fields, four three-row determinants recover $Z^3$ and $W^3$ by two explicit identities. The argument even retains the residue of the prime norm at depths where 289 survives in the next quotient. [The two lines and both cubic identities](CriticalMinors.lean) · [Signed local equations](FourReadings.lean) · [Artin uniformizer versus arithmetic Frobenius](UniformizerReading.lean)

At the earlier 83,521 genuine root assignments the quadratic $17^4+8X^2+11XY+9Y^2$ gave equality. An ordinary input exposes the difference between a bound and an exact reading. At $(0,2023)$ its valuation is 5 while the true length is 4. Three bounding polynomials, $b^2,X^2,Y^2$, attain the exact length jointly at *every* point by taking their least valuation. Any two bounding polynomials over the full domain can both overestimate at one point. That count measures a different thing from the three fixed points used to test one polynomial. [Proofs and boundary cases](bounding-polynomials.md)

## Which field supplies the character?

We construct the character on the actual three roots. Its kernel fixes every root. Its restriction at 17 is trivial, it has nontrivial inertia at the unique prime above 5, and complex conjugation takes it to its inverse. For the degree-six splitting field the pencil calculation improves the previously sufficient class-number bound to **class number one**. It gives explicit generators of norms 7, 8 and 9. Every ideal class has a representative of norm below 17, and these generators account for every prime that could occur in such a representative. [Number-field proof](field-certificate.md) · [Actual character](SplittingCharacter.lean) · [Behavior at 5](AtFive.lean) · [Behavior at 17](LocalSplitting.lean) · [Conjugation](CubicConjugation.lean)

## What the maintained proof took

Community PR #10078 proves exactly when Frobenius commutes with a particular affine inertia action. An earlier sufficient congruence used an exponent for the entire inertia image. The revised result uses the order of the selected action. It removes the extra scalar hypothesis from the local cocycle lemma, and the existing tied-prime argument still supplies its geometric sum where needed. The proof and its caller were merged into the maintained source. [Merged change](https://github.com/leanprover-community/riemann-hypothesis/pull/10078) · [Source at the merge](https://github.com/leanprover-community/riemann-hypothesis/blob/44e0a46d62e7e5083d36a21e1fd75dcbbbc042a7/src/New/Congruences/Selmer/Untied.lean)

Here is a boundary case at an actual prime. Over $\mathbb Q_{103}$ adjoin the 289th roots of unity and a root of $T^{289}-103$. The roots of unity are unramified at 103. Over that unramified field the polynomial is Eisenstein and the extension it generates is totally and tamely ramified of degree 289. Label its roots $\zeta^i u$ by $i$ modulo 289. Inertia is generated by the shift $i\mapsto i+1$. An arithmetic Frobenius lift has the form $i\mapsto103i+c$. It commutes with a shift by $d$ precisely when $102d=0\bmod289$. This holds for $d=17$ and fails for $d=1$. The two shifts have orders 17 and 289, respectively. The action comes from the completion of the rational splitting field $\mathbb Q(\mu_{289},103^{1/289})$. Its affine permutation representation embeds into two-by-two matrices with lower row $(0,1)$. The inertia generator then has a nonzero off-diagonal entry. A coboundary for this representation gives an affine action conjugate by translation to the same linear action, preserving the two commutation results. [Finite arithmetic and the nonscalar shear](At103.lean) · [Local-field background, Milne, Chapter 7](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

## What can be replayed

The paper combines the global ray class sequence with explicit unit and uniformizer calculations. The Lean files prove the finite cubic field action and its local properties, the tame arithmetic and inverse-Frobenius equations, both cube identities, and the implications from the measured local rows to the length cutoff. They also construct both 17-adic coefficient rings and prove the test for the maintained definition of a bounding polynomial **given the pointwise length model**. The identification of the global ray quotient and its specified readings with that model is supplied on paper and remains to be assembled for this example in Lean. The sextic's integrality is formalized. Its norm, trace basis and ideal-class exhaustion are independently calculated in the field note. [Typed length hypotheses](SelmerCutoff.lean) · [Project predicate and single-point conclusion](TestsAtPrecision.lean) · [Integral sextic](SexticArithmetic.lean)

With this directory and its sibling `selmer-length-at-seventeen` in place, run the following from this directory against the pinned checkout. The driver builds the imported libraries, compiles the new modules and the four earlier dependencies into an empty directory, prints the theorem assumptions and runs both exact-arithmetic programs. The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`, with Mathlib `31ce06eaadf4` and Tau Ceti `2a9233e5be32`. The two tested source revisions are the preceding research edition and the revised community contribution. [Earlier source tree](https://github.com/Grativy6/riemann-hypothesis/tree/e0438e3503da10e3158e77c1af3cbf0bc407bc65) · [Community revision](https://github.com/Grativy6/riemann-hypothesis/tree/c719361a3e8e7c5bf20bcdcb1878de49e7830767)

```sh
python3 replay.py /path/to/pinned/community/checkout
python3 critical_primes.py
python3 field_basis.py
```

Christopher Daniel Pang's PAL, PECAN, PEA, APCI and SEED supplied the questions about which distinction survives and who can inspect it. The two-prime datum comes from the previous Pang–Hearthline research in this fork. The Selmer definitions, the local reciprocity formalization and the general number theory have their own sources linked above. The maintainers' review covered the change in PR #10078. The longer concrete example is a separate research result. [Earlier experiments and provenance](../selmer-length-at-seventeen/README.md)
