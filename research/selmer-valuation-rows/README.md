# Two squares and one mixed reading

Christopher Daniel Pang’s PAL research program, developed with Hearthline · 28 November 2026

Write down three measurements of the same value $v$ in a module. The first two ask for $x^2v=0$ and $y^2v=0$. The third asks for $xyv=0$. **Can the third erase a value that passed both squares?** We give one arithmetic input for which every valuation ring answers no, yet another permitted coefficient ring answers yes. At one point the difference is exactly one copy of the additive group $\mathbb Z/17$. [Same-input theorem](SameArithmeticInput.lean)

## Why every valuation ring gives the same answer

In a valuation ring any two elements are comparable for divisibility. If $y=cx$, then $xyv=c(x^2v)=0$. If $x=cy$, then $xyv=c(y^2v)=0$. This argument works on every module over the ring. It gives literal equality of the two spaces of solutions, including when the representation is twisted. The underlying ideal example is classical. Swanson and Huneke give $xy$ integral over $(x^2,y^2)$ as Example 1.1.2. The polynomial relation is $(xy)^2-x^2y^2=0$. [Valuation proof](ValuationRows.lean) · [Twisted arithmetic points](ArithmeticGap.lean) · [Swanson and Huneke, *Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/`iswanso/book/SwansonHuneke.pdf)

## Where the measured value comes from

Use the maintained project's absolute Galois group of $\mathbb Q$, its one-dimensional trivial representation and the finite set of places above 103. Let $X,Y$ be independent variables over $\mathbb Z$. Fix a group element $\sigma$ and read $v=z(\sigma)$ for a locally constant additive character $z$ unramified outside those places. The two systems put the coefficients $X^2,Y^2$, and then $X^2,Y^2,XY$, at this very same $\sigma$. These are rows in the project's own `relEval` and `selmerModule` definitions. [Source definitions](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/OneSystem.lean) · [Rows over the polynomial ring](ArithmeticGap.lean)

There is an arithmetic way to choose $\sigma$ before either evaluation. The action on the 103rd roots of unity maps the Galois group onto $(\mathbb Z/103)^\times$. This cyclic group has order $102=6\cdot17$. Take exponents relative to a generator and reduce them modulo 17. The result is a surjective, locally constant additive character $u$ killed on inertia away from 103. Choose $\sigma$ above a generator. Then $u(\sigma)=1$. For any coefficient value $b$ killed by 17, $z(g)=u(g)b$ gives a cocycle with $z(\sigma)=b$. This supplies actual readings to test. [Cyclotomic construction](CyclicCharacter.lean) · [Character with any prescribed admissible value](SelmerObservation.lean)

## One lost residue

Take $C=\mathbb Z[\epsilon,\eta]/(\epsilon^2,\eta^2)$, send $X,Y$ to $\epsilon,\eta$, and use the coefficient module $C/17C$. Every value has unique coordinates $a+b\epsilon+c\eta+d\epsilon\eta$ modulo 17. Both squares vanish identically. Multiplication by the mixed term gives

$$
\epsilon\eta(a+b\epsilon+c\eta+d\epsilon\eta)=a\epsilon\eta .
$$

The coefficient of $\epsilon\eta$ in $\epsilon\eta$ is 1. The mixed equation therefore holds precisely when $a=0$ modulo 17. There are $17^4=83{,}521$ possible coefficient values before the extra equation and $17^3=4{,}913$ afterward. These numbers count values at $\sigma$. To compute the quotient of the full cocycle spaces, send a cocycle to the constant coefficient of its value there. Its kernel consists exactly of the cocycles obeying the third row. It is onto $\mathbb Z/17$ because $u$ reaches 1. The first isomorphism theorem gives the claimed additive quotient. [Coefficient ring](ThickPoint.lean) · [Exact quotient of the Selmer modules](LossOfOneReading.lean) · [Elementary finite calculation](count_readings.py)

One can also characterize every scalar row at this chosen element. Given an arbitrary set $T$ of scalar rows, an extra scalar $r$ imposes nothing on any module killed by 17 exactly when $r$ belongs to the ideal $(17,T)$. Membership suffices by linearity. In the other direction, try the module $R/(17,T)$ and read its class of 1 using $u$. The extra row kills that class precisely when $r$ was already in the ideal. [Proof for a general cyclic observation and annihilator](SelmerObservation.lean)

## Which rings see it?

For the principal quotients used by `selmerAtPoint`, the square argument extends to every integrally closed domain. Write a coefficient value as $b$ modulo $a$. If $a\mid x^2b$ and $a\mid y^2b$, then $a^2\mid(xyb)^2$. For $a\ne0$, the fraction $xyb/a$ has its square in the ring and hence is integral over it. Integral closedness puts the fraction in the ring, giving $a\mid xyb$. For $a=0$ the same implication follows from the absence of zero divisors. [Principal-quotient theorem](NormalObservers.lean)

Merely assuming the coefficient ring has no zero divisors leaves room for a different answer. Inside $\mathbb Z[t]$ take the polynomials with zero linear coefficient, coefficients at degrees 2 and 3 divisible by 17, and coefficient at degree 5 divisible by 289. All other coefficients are free. This is a subring. In a product, the potentially troublesome degree-five terms come from degrees $2+3$ and $3+2$, and each contributes two factors of 17. Now take $x=17t^2$ and $y=17t^3$.

| Product | Quotient on dividing by 17 | Is the quotient in the subring? |
| --- | --- | --- |
| $x^2=289t^4$ | $17t^4$ | Yes |
| $y^2=289t^6$ | $17t^6$ | Yes |
| $xy=289t^5$ | $17t^5$ | No. In degree five only multiples of 289 are allowed. |

At this integral-domain point, the same arithmetic character with value 1 modulo 17 passes both square rows and fails the mixed row. Thus a characteristic-zero integral domain, measured through the actual `selmerAtPoint` principal quotient, can separate the two systems. [Subring and its coefficient proof](IntegralOrder.lean) · [One Galois element for all the comparisons](SameArithmeticInput.lean)

## Can the list of equations end?

The upstream matrix has finitely many columns. Its rows can be indexed by an infinite set. If the span of those rows is finitely generated over the source ring, choose finitely many **original rows** spanning it. After any coefficient map, every omitted row is still a linear combination of the selected rows. A column of module elements killed by all the selected rows is therefore killed by them all. The finite choice works at every subsequent point, even after a change of ring that fails to preserve other exact sequences. For a Noetherian coefficient ring and finitely many twist variables, the polynomial ring is Noetherian and this hypothesis holds. The resulting finite list of maximal minors gives the least valuation equal to the Selmer length at every discrete valuation ring point. The proof gives existence without an effective size bound. [Finite rows and finite valuation readings](FiniteRows.lean)

Here is why the hypothesis matters. Give the coefficient ring an independent variable $X_i$ for each natural number. At the same chosen arithmetic reading put in the row $X_i z(\sigma)=0$ for every $i$. For any finite selection, choose an omitted index $j$. Specialize into the 17-adic integers by setting $X_j=1$ and every other variable to zero. The selected rows allow $z(\sigma)=1$ in the residue field. The full set requires $z(\sigma)=0$. One fixed Galois element, one fixed target ring, and one fixed coefficient module work no matter which finite rows were selected. [Arithmetic counterexample for finite subsets](UnboundedRows.lean)

Even a finite list of **new** polynomial measurements can miss a change of length. Choose $j$ outside the union of all variables in the proposed list. Compare the all-zero point with the point where only $X_j=1$. Every polynomial on the list has exactly the same value at the two points. At the first point all rows vanish. At the second they impose $z(\sigma)=0$. The arithmetic character supplies a cocycle with value 1, so the second module is a proper submodule of the first. The first has finite length because its cocycles are determined by a finite table of values in the 17-element residue field. Proper inclusion therefore makes the length strictly smaller. With no twist variables, the proposed measuring polynomials have only a constant coefficient in the original coefficient ring. Consequently the literal least-valuation formula of `OneSystem` cannot in general be made finite over unrestricted coefficient rings. [Two points with identical polynomial readings and different lengths](LengthReadings.lean)

## Where the maintained proof uses this

The upstream length theorem supplies a set of polynomials; it allows an infinite set. The line argument chooses a polynomial sharp at its selected valuation and uses a bound at other points. Its coefficient ring in this application is the ring of integers of a finite extension of $\mathbb Q_\ell$. The counterexamples above test what stronger conclusions could be drawn from that interface. The cocycle and mixed row used here were supplied as our inputs. The RH deduction at the cited lines uses its own class and tie relations and asks for the valuation estimate. [Set of readings in OneSystem](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/OneSystem.lean#L414) · [Downstream use in Line](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/Line.lean#L335)

Chris Pang’s question about keeping the same reading as the frame changes motivated these tests. PAL supplied the order of the distinctions and PECAN the question of which conclusions they support. The concrete group, coefficient maps, and counterexamples above state the mathematical contribution of this investigation. The maintained community proof supplied the objects under test. Its authorship and the classical ideal example have their own provenance.

## Reproduce the calculation

Run `python3 research/selmer-valuation-rows/count_readings.py` for a standalone finite count. For the formal companions, install the pinned toolchain and build the project, then run `bash research/selmer-valuation-rows/replay.sh`. To use an already built stock checkout, pass its root as the script's one argument. The runner compiles each companion into a fresh temporary directory. Its import check tests that the final project declarations `riemannHypothesis` and `New.grh` are absent. [Replay script](replay.sh) · [Imports and theorem dependencies](ImportBoundary.lean)

Only the two proof simplifications in the quotient calculation were submitted upstream. One uses linearity of a finite sum after grouping its indices. The other uses constancy on cosets to construct the descended function directly. A 1,436-head screen identified two neighboring proposals, both of which built alongside this change in a separate checkout. [Community PR #9938](https://github.com/leanprover-community/riemann-hypothesis/pull/9938) · [Pushforward calculation](PushPull.lean) · [Neighbor #9253](https://github.com/leanprover-community/riemann-hypothesis/pull/9253) · [Neighbor #9679](https://github.com/leanprover-community/riemann-hypothesis/pull/9679)
