# When a failed sample finds a root

Christopher Daniel Pang’s PAL research program, developed with Hearthline · 28 November 2026

The maintained twisting proof picks a bound on root-of-unity orders **before** it receives the polynomials it must evaluate. Its next caller already knows how many polynomials it has. That one piece of information lets the caller remove an entire sampling allowance.

**Fixed-family theorem.** Fix a prime $p$, a positive rational starting radius $\rho$, a finite total valuation budget $B$ and an upper bound $k$ on the number of polynomials. There is an order bound $p^H$ that works for all their degrees, coefficients, starting points and finite numbers of variables. If the starting coordinates have valuation at least $\rho$ and the initial readings sum to at most $B$, one common tuple of $p$-power roots of unity gives **each polynomial a valuation at most its own starting reading**. Each coordinate $\zeta-1$ has valuation at most $\rho$. [Community proof](../../src/New/Congruences/Selmer/FixedFamilySampling.lean) · [Independent route from interpolation](FixedFamily.lean)

Zero sampling loss allows a lower valuation as well as equality. The guaranteed order bound can grow through all $k+1$ stages.

The changed simultaneous-powers lemma applies this to the fixed list of pairs $(i,j)$ with $1\le j\le m$. Its statement loses both the positive sampling error and the upper bound on the number of coordinates. The final anticyclotomic twisting theorem can use the full allowance for the radius at which the starting estimates and tame ramification are controlled. [The submitted change, PR #9951](https://github.com/leanprover-community/riemann-hypothesis/pull/9951) · [Integrated caller](../../src/New/Congruences/Selmer/GeneralTheorem.lean)

## What a failure tells you

Write $v(p)=1$, $v(0)=\infty$. For an integral one-variable polynomial $g$, its Gauss valuation at radius $s$ is the minimum of $v(g_i)+is$ over its coefficients. An equivalent description adds $\min(v(\alpha),s)$ for each integral root $\alpha$, counted with multiplicity, to the Gauss valuation at zero. At a point $y$ with $v(y)=s$, roots with $v(\alpha)\ne s$ contribute exactly the amount already in the Gauss reading. Consequently an evaluation exceeding the original bound must have encountered a root with $v(\alpha)=s$. [Project's two root-sum identities](https://github.com/leanprover-community/riemann-hypothesis/blob/88806fabff74f8356ff3fd98dfa76211087ee8dd/src/New/Congruences/Selmer/RootsOfUnity.lean#L152)

Keep that root. Suppose its valuation is between $a>0$ and the original radius $\rho$. At the original radius it contributes its full valuation. At any radius $r\le a/2$ it contributes only $r$. All other root contributions can only fall. Thus

$$v_r(g)+r\le v_\rho(g).$$

The positive-error sampler can choose a common point with reading at most $v_r(g)+r$ for every polynomial, by starting at points attaining the Gauss valuations at $r$. The recorded root makes that allowance affordable for its polynomial. A polynomial that still misses its original bound must be a different one.

For a count of $k$, plan at most $k+1$ stages. After a stage with order bound $p^H$, every nontrivial sampled root has a known positive lower bound on $v(\zeta-1)$. This lower bound is available **before** the polynomial inputs. Choose the next radius at most half that small and keep a list of the polynomials for which a root has been located. Each failure removes an index from the remaining list. One stage must succeed simultaneously. Taking the largest of the planned order bounds preserves the allowed orders. Move one coordinate at a time. Since each valuation stays below its previous value, the same budget and order bound work for the next coordinate. [The root and its saved valuation](RememberedRoot.lean) · [Finite-family argument](FixedFamily.lean) · [Coordinate transfer](CoordinateTransfer.lean)

For a pencil example at 17, take $g(T)=T-(\xi-1)$ with $\xi$ primitive of order 289. Sampling at $\xi-1$ gives zero and infinite valuation. At any primitive $17^3$-rd root $\zeta$, the valuation of $\zeta-1$ is $1/4624$. The root of $g$ has valuation $1/272$. Their difference therefore has valuation $1/4624$, a saving of $1/289$ from the reading at $T=0$. For many polynomials the sampler chooses the point jointly and uses such savings to control the other root contributions.

## The exact cost at one order

Put $N_h=\varphi(p^h)=(p-1)p^{h-1}$ and $r_h=1/N_h$ for $h\ge1$. Call the primitive roots of this one order a shell. Let $m$ be the number of roots of $g$ with valuation $r_h$, counted with multiplicity. Roots at other valuations contribute equally to the sample and its local Gauss reading.

For $m<N_h$, the largest possible **least excess over the Gauss reading at $r_h$** is

$$
L_h(m)=\frac1{N_h}\sum_{t=1}^{h-1} N_t\left\lfloor\frac{m}{N_t}\right\rfloor .
$$

A fixed prefix of just $m+1$ primitive points suffices. A monic product over the preceding $m$ points attains the bound. At $m=N_h$ all the candidates can be zeros at once. [Integer counts](ShellIndices.lean) · [Cyclotomic distances](CyclotomicNodes.lean) · [Upper bound and extremal polynomial](ShellSampling.lean)

To see the formula, choose a primitive root $\omega$ and enumerate $\omega^u-1$ in increasing order of the exponents $u$ prime to $p$. For unequal exponents $u,w$, multiply their difference valuation by $N_h$. The answer is $p^{v_p(u-w)}$. It counts 1 plus $N_t$ for every depth $1\le t<h$ where the exponents agree modulo $p^t$. The $N_t$ unit residues at that depth recur periodically in the enumeration.

Form the monic polynomial $F$ whose roots are the $m$ same-valuation roots of $g$. At $m+1$ distinct nodes $y_j$, Lagrange interpolation gives

$$1=\sum_{j=0}^{m}\frac{F(y_j)}{\prod_{i\ne j}(y_j-y_i)}.$$

At least one term has norm at least one. At that node the valuation of $F(y_j)$ is at most its own denominator valuation. In the first $m+1$ nodes there are at most $\lfloor m/N_t\rfloor$ **other** exponents in its residue class at depth $t$. Subtracting the baseline $m/N_h$ gives the displayed upper bound. Conversely, mark the first $m$ nodes as roots. Every class at depth $t$ now contains at least $\lfloor m/N_t\rfloor$ marks. Every unmarked node pays at least the displayed excess, and the next node pays exactly that amount. The argument holds for all integral polynomials in the specified class, including ones with roots outside the shell. [Interpolation proof](SampleInterpolation.lean) · [Exact root count of the extremizer](ConcreteShells.lean)

At order 289 there are 272 candidates in sixteen residue classes modulo 17. The formula becomes $\lfloor m/16\rfloor/17$. Fifteen marks leave a class untouched. Sixteen balanced marks force an excess of $1/17$ at every unmarked candidate. Placing sixteen in one class leaves fifteen classes with a zero-excess choice. [Interactive board](primitive-root-board.html) · [Independent finite arithmetic](count_shells.py)

## When the size of the list is unknown

On each admissible shell let $b_h$ be the first $m$ for which $m=N_h$ or $L_h(m)>\delta$. The strict comparison matters because the allowed loss includes equality. For a finite collection $K$ of shells with $r_h\le\rho$, the exact budget threshold is

$$C(K,\delta)=\sum_{h\in K}\frac{b_h}{N_h}.$$

For **every finite family supplied after $K$**, one common choice is guaranteed to keep every evaluation below its own starting valuation plus $\delta$ exactly when $B<C(K,\delta)$. For sufficiency apply the one-shell bound to the product of the polynomials. The total mass of its roots across the disjoint shells is at most its starting Gauss valuation. Below $C$, at least one shell has fewer than $b_h$ matching roots. There the product bounds the sum of the individual nonnegative excesses, hence each excess. For necessity take one extremal polynomial per shell and start them all at zero. Their initial valuations sum to $C$ and the designated polynomial blocks each candidate on its shell. A single product of all these blockers gives the same sharp threshold for the separate comparison to the Gauss valuation at the **sampled** radius. [Exact family threshold](FamilyBudget.lean) · [Single-product comparison](LocalBudget.lean)

For $p=17$, orders 17 and 289 and tolerance $1/17$, the blocking counts are 16 and 32. The budget at failure is $16/16+32/272=19/17$. All 16 primitive points are hit at the first order. At the second, 32 balanced marks force $2/17$, which exceeds the allowed $1/17$.

At zero tolerance the cost of blocking shell $h$ is $(p-1)/N_h=p^{1-h}$. If $h_*$ is the first admissible positive order exponent, the sum over all such shells is

$$\sum_{h=h_*}^{\infty}p^{1-h}=\frac{p}{N_{h_*}}.$$

Below this limit a finite prefix already exceeds $B$, and zero-error sampling is uniform in the family size. At or above it, every proposed finite cutoff can be defeated by a finite family chosen afterward. This is also the exact condition in the maintained multivariate statement with $\epsilon=0$ and at least one coordinate allowed. At $p=17,\rho=1/16$ the limit is **$17/16$**. With the family size fixed in advance, every finite budget works, including $17/16$. The two conclusions differ in the order of their quantifiers. [Geometric sum](ZeroBudget.lean) · [Uniform endpoint](UniformEndpoint.lean) · [Separation at the boundary](ConcreteShells.lean)

Positive tolerance has a different cost. The floor-sum formula bounds $L_h(m)$ above by $(h-1)m/N_h$. Blocking a shell then requires at least a harmonic share at large $h$. The total cost of blocking all admissible shells diverges. This gives the positive-error sampling input to a second derivation of the fixed-family result, starting from the interpolation argument above. [Independent positive sampler](PositiveShells.lean) · [Proof dependency check](ImportBoundary.lean)

## Attribution and replay

Chris Pang's PAL question supplied the order of this investigation. A failed measurement justifies carrying a particular root into the next comparison. PECAN and PEA distinguish the data fixed before the order bound from the data the sampler receives afterward. The community source supplies the Gauss valuations, cyclotomic geometry and the twisting application. Lagrange interpolation and valuation-minimizing orderings have established histories. Bhargava's treatment of $p$-orderings and fixed divisors, in particular Theorem 9 for integer subsets, gives a precedent for the extremal products. Here the floor sum and the uniform-family comparison are derived directly for the project's cyclotomic nodes. [Bhargava, *The Factorial Function and Generalizations*, 2000](https://doi.org/10.2307/2695734)

Run `python3 research/primitive-root-sampling/count_shells.py` for the exact finite checks, or open `primitive-root-board.html` locally. In a built checkout run `bash research/primitive-root-sampling/replay.sh` to compile the companions in a fresh temporary directory. An optional argument selects a separately built stock checkout at `88806fabff74f8356ff3fd98dfa76211087ee8dd`. The independent derivation checks for a dependency on the old positive-error sampling theorems as well as the project's final RH declarations. [Replay](replay.sh)
