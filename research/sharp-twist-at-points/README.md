# The eighteenth point

Christopher Daniel Pang’s PAL research program, developed with Hearthline · 28 November 2026

**Can a polynomial that measures a Selmer module exactly at one point also measure it exactly at the next seventeen?** Here is one arithmetic family, with one twist variable and a fixed 17-adic coefficient ring, in which any seventeen prescribed points can share a globally valid polynomial. Eighteen explicit points cannot. The obstruction applies to polynomials of arbitrary degree. [Eighteen-point board](eighteen-points.html) · [Statement in the project's own definitions](ActualBoard.lean)

The question follows an earlier calculation that gave a finite list of polynomials over Noetherian coefficients. A finite list lets us take the least of several readings. The present question asks when one chosen member, or even one newly constructed polynomial, can give the exact answer simultaneously. The maintained proof chooses its sharp polynomial after specifying a point. In the line argument the tied and untied modules each get their own choice. [Earlier calculation](https://github.com/Grativy6/riemann-hypothesis/blob/5a14357db89e1d5159d0eca4c7af8285e1e1a6c2/research/selmer-valuation-rows/README.md) · [Quantifiers in OneSystem](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/OneSystem.lean#L434) · [The choices in Line](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/Line.lean#L335)

## The calculation you can do on a scrap

Write $v(t)$ for the number of factors of 17 in a 17-adic integer. Set $v(0)=\infty$. The module below has length

$$L(t)=\min(2,v(t)).$$

A person allowed to cap a reading at two can compute the entire answer from $t$. The formal sharpness condition asks for a single polynomial $P$ whose **raw valuation** equals $L(t)$ at the chosen points. It must also bound the length from above everywhere.

Use $t=17$ and the seventeen points $t=289j$ for $j=0,\ldots,16$. The first asks for length one. All the others ask for length two. In fact all seventeen deep points give the very same twist modulo 289. More generally, congruent twist coordinates modulo the coefficient level give literally equal Selmer submodules for any of the maintained systems. [Congruence proof](SameReducedPoint.lean)

Suppose $P$ works on the board. Its value at zero must have valuation two, so write its constant term as $289c$. Every polynomial has the exact expansion

$$P(T)=289c+dT+T^2Q(T).$$

At $T=17$, the constant and higher terms are divisible by 289. Exactness forces $d$ to be a unit modulo 17. Now go around the other seventeen points. At $T=289j$,

$$P(289j)/289\equiv c+dj\pmod {17}.$$

A nonzero slope runs through every residue, so exactly one $j$ makes this zero. There $P(289j)$ has at least three factors of 17, while the module still has length two. Higher coefficients cannot change this congruence. For example, $P(T)=T+289$ reads exactly at seventeen of the points. At $T=4624$ it gives $4913=17^3$. The module there still has length two.

Remove one of the deep points, indexed by $j$, and $T-289j$ works on every remaining point. Remove 17 instead and the constant 289 works. The degree-independent calculation also gives a small exhaustive control. There are 289 pairs of constant and slope residues. Of these, 288 miss exactly one point and the remaining pair misses all eighteen. [Proof](FiniteBoard.lean) · [Exact finite count](count_points.py)

## The arithmetic on the other side of that formula

Let $G$ be the absolute Galois group of $\mathbb Q$ used by the project. Its action on the 3469th roots of unity surjects onto the units modulo 3469. The prime 3469 has $3468=12\cdot289$ units, a cyclic group. Reduce exponents of a generator modulo 289 to get a surjective character $h:G\to\mathbb Z/289$. It is locally constant and vanishes on inertia away from 3469. Choose $\sigma$ with $h(\sigma)=1$ before choosing the coefficient ring or the twist point. [Arithmetic datum](CyclicDatum.lean)

Let $k(g)$ be the representative of $h(g)$ in $\{0,\ldots,288\}$. Start with the trivial rank-one representation. Supply the fixed linear rows $z(g)=k(g)z(\sigma)$ for all $g$. At the point $t$, the project's `pointTwist` acts by $(1+t)^{k(g)}$. Write $b=z(\sigma)$. The cocycle rule at $(\sigma,\sigma)$ gives $2b=b+(1+t)b$, hence $tb=0$. Once $tb=0$, every power of $1+t$ fixes $b$. At $(\sigma^{288},\sigma)$ the exponent wraps to zero and the same rule gives $289b=0$.

These conditions suffice. Starting with any $b$ killed by both $t$ and 289, set $z(g)=k(g)b$. Adding exponents modulo 289 preserves that value. The twist acts trivially on all multiples of $b$, and the fixed rows, local constancy and inertia conditions hold. Evaluation at $\sigma$ is therefore a linear equivalence from the whole Selmer module to $B[t]\cap B[289]$, for any coefficient module $B$. [Exact reading equivalence](MarkedTwist.lean)

For $B=O/(17^M)$ with $M=1$ or $2$, only the $t$-torsion remains to be measured. In a discrete valuation ring, if $a=17^M$ divides $t$, multiplication by $t$ kills all of $O/(a)$. If $t$ divides $a$, write $a=ts$. The kernel consists of the multiples of $s$ modulo $a$ and is isomorphic to $O/(t)$. Thus its length is $\min(v(a),v(t))$. The one-by-one relation matrix gives a second derivation. Its two maximal minors are exactly $a$ and $t$. This holds after every coefficient map into a characteristic-zero discrete valuation ring allowed by the theorem. [The matrix and the lengths](ScalarLength.lean)

## When one polynomial can cover a set of points

Here is the general answer for $L_a(t)=\min(v(a),v(t))$ in any discrete valuation ring $O$ with nonzero nonunit $a$. A polynomial $P$ is a global upper bound precisely when $a$ divides $P(0)$. Necessity comes from measuring at zero. For sufficiency write $P(t)=P(0)+tQ(t)$.

A set $S$ of points admits one globally bounding polynomial sharp on all of $S$ precisely when at least one of these conditions holds.

1. Every point in $S$ is a unit or a multiple of $a$.
2. The residues of $y$ for which $ay\in S$ omit an element of the residue field.

For the first condition take $a+T^2$. For a unit input its value is a unit. At $T=ay$ it equals $a(1+ay^2)$, with unit second factor. For the second condition let $c$ lift an omitted residue and take $T-ac$. At a point of valuation less than $v(a)$ the translated term has the same valuation as the point. At $ay$, the factor $y-c$ is a unit.

For necessity, let $P(T)=ac+dT+T^2Q(T)$. An intermediate point $0<v(t)<v(a)$ forces $d$ to be a unit if the reading is exact. At every deep point $ay$, the residue of $P(ay)/a$ is $\bar c+\bar d\bar y$. One residue must be omitted to keep that factor a unit. This proves both directions. [Arbitrary point sets](SharpAtPoints.lean)

If the residue field has $q$ elements and an intermediate point exists, the smallest obstructing set has **exactly $q+1$ points**. Among any $q$ points containing an intermediate one there are at most $q-1$ deep points. Conversely, choose one intermediate point and one deep point above each residue. For an infinite residue field every finite set leaves room for a shift, while the set of all points still obstructs one polynomial whenever an intermediate point exists. Divisibility of the constant coefficient is preserved by every ring map. This is why the positive result for any seventeen points satisfies the project's full `BoundsSelmer` requirement. [Least size and infinite residue fields](ResidueArity.lean) · [Transfer to BoundsSelmer](ActualBoard.lean)

## Which twists are genuine characters?

Every point on the eighteen-point board gives a multiplicative character **modulo 289**. Indeed $17\mid t$, so the binomial expansion gives $(1+t)^{17}\equiv1\bmod289$. In the project's finite coefficient module the twist therefore depends multiplicatively on $h$. [Reduced character](RootPoints.lean)

Now require $1+t$ itself to have 17-power order in a characteristic-zero coefficient DVR where 17 is a nonunit. The result changes. For $17\mid t$ one has $(1+t)^{17}-1=17t\cdot u$ for a unit $u$. Write $t=17y$ and expand through the quadratic term. The linear coefficient is 17 and the quadratic coefficient is $136=8\cdot17$. After factoring $17t$, the remaining factor is 1 modulo the maximal ideal. Iterating shows that the only 17-power root point with $17\mid t$ is $t=0$. The single polynomial $T+289$ is consequently sharp at **every** 17-power root point over every such coefficient DVR. At zero it has value 289. At other root points $v(t)<v(289)$, so adding 289 preserves the valuation. [Full root-point theorem](RootPoints.lean)

This positive result in fact covers **every** characteristic-zero DVR allowed by the project's `BoundsSelmer` quantifiers for this family. If 17 becomes a unit, the target length is zero. Reduction to the target residue field is then injective on the source $\mathbb Z_{17}$, since every nonzero 17-adic integer is a unit times a power of 17. If $t+289$ vanished in that residue field, $1+t$ would reduce to $-288$. No odd power of the integer $-288$ equals one. Hence $t+289$ is a unit there as well. The polynomial is a global upper bound at arbitrary points and attains equality at every 17-power root point. [All allowed coefficient targets](AllRootTargets.lean)

There are nonzero examples in the coefficient rings the maintained proof uses. Take a primitive 289th root $\zeta$ in the integers of a finite 17-adic extension. The factorization $\Phi_{289}(1)=17$ has $\varphi(289)=272$ factors $1-\zeta^j$. For $j$ coprime to 289, $1-\zeta$ and $1-\zeta^j$ divide each other by the geometric sum, using the inverse of $j$ modulo 289 for the return direction. Each factor has the same valuation. With $v(17)$ normalized to one, the module at $\zeta-1$ and the polynomial $T+289$ therefore **both read $1/272$**. [Actual coefficient-ring witness](CyclotomicReading.lean) · [Project's cyclotomic valuation identity](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/Lib/General/NumberTheory/GaussValuation.lean#L441)

## The strict cutoff in two callers

For a torsion module $X$ over a DVR, the $a$-torsion $X[a]$ is all of $X$ when its length is strictly less than $v(a)$. To see why, take a torsion element $z$ with $az\ne0$. Its annihilator is a nonzero principal ideal $(b)$. Comparing divisibility gives $b=ac$. Then $cz$ is killed by exactly the multiples of $a$, providing an injection $O/(a)\hookrightarrow X[a]$. A proper $a$-torsion submodule must already have length at least $v(a)$. The injection itself needs only the torsion hypothesis on the selected element.

We submitted this map and the shared cutoff to the maintained project. It gives both the Ribet and Selmer callers the assertion they need. For the latter it gives equality of finite and divisible lengths. The same arithmetic family tests the strictness of the cutoff. At $t=0$ with finite coefficients modulo 17 its length is one. In $\operatorname{Frac}(\mathbb Z_{17})/\mathbb Z_{17}$ it sees all the 289-torsion and has length two. Equality of the finite reading with $v(17)=1$ permits this loss. [Community PR #9940](https://github.com/leanprover-community/riemann-hypothesis/pull/9940) · [Threshold counterexample](ActualBoard.lean)

## Provenance and replay

Chris Pang’s PAL supplied the order of the question. Keep the marked arithmetic element and defining rows fixed, change the point, and record which conclusions survive. PECAN and PEA keep separate the point at which a bound is attained and the points at which someone is entitled to reuse it. The arithmetic definitions under test come from the maintained community source. The example uses its own explicitly specified character and relation set. The production line argument uses its class and tie relations. These calculations locate the scope of the polynomial choice and of the strict cutoff.

Run `python3 research/sharp-twist-at-points/count_points.py` for the finite calculations. Open `eighteen-points.html` in a browser to move the missed point. From a built checkout, `bash research/sharp-twist-at-points/replay.sh` compiles the companions into a fresh directory. Its optional argument is the root of a separate stock checkout built at `88806fabff74f8356ff3fd98dfa76211087ee8dd`. The final project theorems `riemannHypothesis` and `New.grh` are absent from the research imports. [Replay](replay.sh) · [Import check](ImportBoundary.lean)
