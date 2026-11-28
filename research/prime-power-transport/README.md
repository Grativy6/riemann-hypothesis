# What does taking a power cost near one?

Chris Pang and Hearthline · 28 November 2026

The community twisting argument takes a `j`th root to build a sampling point, then takes the `j`th power of a root of unity. Both steps use a bound in terms of the largest allowed exponent. Chris’s instruction to turn an operation both ways suggests keeping the part of the exponent divisible by the chosen prime. The two operations have different domains, which matter at the boundary. [Root step](https://github.com/leanprover-community/riemann-hypothesis/blob/d3002e0313fc9ecbe64a9a268c732510639125f0/src/New/Congruences/Selmer/GeneralTheorem.lean#L355) · [Power step](https://github.com/leanprover-community/riemann-hypothesis/blob/d3002e0313fc9ecbe64a9a268c732510639125f0/src/New/Congruences/Selmer/GeneralTheorem.lean#L452)

Fix a prime $p$. Work in the ring of integers of an algebraic closure of $\mathbb Q_p$. Write $v(p)=1$, $v(0)=+\infty$, and $F_j(u)=(1+u)^j-1$. Higher valuation means closer to zero.

## Taking a root

Write $j=p^a d$ with $p\nmid d$. If $v(z-1)>0$, each term of $1+z+\cdots+z^{d-1}$ is congruent to $1$ in the residue field. Their sum is congruent to $d$, which is nonzero in that field. Its valuation is therefore zero. The identity
$$z^d-1=(z-1)(1+z+\cdots+z^{d-1})$$
gives $v(z^d-1)=v(z-1)$.

Given $x$ with $v(x)\ge\rho>0$ and an integer $q\ge1$, some root $u$ of $F_q(u)=x$ has $v(u)\ge\rho/q$. Indeed, the monic polynomial $F_q(U)-x$ has $q$ integral roots counted with multiplicity. Their product is $\pm x$. If $x\ne0$, the largest valuation is at least the average. If $x=0$, take $u=0$. Apply this first with $q=p^a$, then lift through $F_d$ using the same argument. The second lift has strictly positive depth, so the geometric sum identity preserves its full depth. Thus a $j$th root can be chosen with
$$v(u)\ge\rho/p^a.$$

For $0<v(x)=s\le1$ this is sharp for every lift of positive depth. To see why, expand $(1+u)^p-1$. Every nonleading term is a positive power of $u$ multiplied by a binomial coefficient divisible by $p$. At positive depth its valuation exceeds $1$. If the output has valuation at most $1$, the sole term that can supply it is $u^p$. Its valuation is $p\,v(u)$. Work backward through the $a$ prime-power steps and apply the preceding geometric sum identity for $d$. The resulting depth is exactly $s/p^a$. This last sharpness argument is given on paper.

## Raising a root of unity to a power

Let $\zeta$ have order $p^n$. If that order divides $j$, then $\zeta^j-1=0$ has infinite valuation. Otherwise $a=v_p(j)<n$, and $\zeta^j$ has order $p^{n-a}$. For a primitive root of order $p^b$ with $b\ge1$, its distance from one has valuation $1/\varphi(p^b)$. To derive this, evaluate the cyclotomic polynomial at one. Its value is $p$, and its linear factors run over the primitive roots. Every $p$-power root reduces to one in residue characteristic $p$. All primitive powers have equal depth by the geometric sum identity. The $\varphi(p^b)$ equal depths therefore sum to one. Taking the ratio of the two totients gives
$$v(\zeta^j-1)=p^a\,v(\zeta-1).$$
The formal proof packages the project’s primitive-root formula with the order test and includes the identity root and exponent zero. [Original primitive-root calculation](https://github.com/leanprover-community/riemann-hypothesis/blob/d3002e0313fc9ecbe64a9a268c732510639125f0/src/Lib/General/NumberTheory/GaussValuation.lean#L459)

## Seventeen on paper

For $z=18$, dividing $18^j-1$ by $17$ leaves a number congruent to $j$ modulo $17$, by the binomial theorem. Exponents $1$ through $16$ keep the depth at one. Exponent $17$ gives depth two, since the first term in $(1+17)^{17}-1$ is $17^2$ and every higher term is divisible by $17^3$.

For a primitive root of order $289$, exponent $16$ keeps depth $1/272$, exponent $17$ gives $1/16$, and exponent $289$ gives infinity. The integer check enumerates the order in a cyclic group and counts its generators. The cyclotomic calculation above supplies the conversion from those counts to depths. Dropping positive depth changes the first claim. At $z=-1$ and $p=17$, squaring takes depth zero to infinity although $17$ does not divide two.

## What this buys the callers

For the exponents $1$ through $m$, the largest price in the root-lifting calculation is the largest power of $p$ at most $m$. At $p=17$ and $m=16$ the price is one on every input of positive depth. The original proof's choice to divide by sixteen is conservative. In the forward direction, once a power kills a root, the infinite reading has to be handled separately.

A caller demanding $v(\zeta-1)\le r/m$ still owns that exact requirement. Replacing the right-hand side by the larger $r/p^a$ gives a weaker bound on the chosen root. The improved lifting estimate alone cannot discharge the original stronger output requirement. The exact tame-inertia sum is derived below.

The inspection question comes from Pang’s PAL practice of retaining which distinctions survive a change in representation. The calculations use arithmetic of principal units, finite cyclic groups and the project’s valuation conventions. The local identities above apply to the two power maps in this construction.

## Where the tame budget actually goes

For twist polynomials $X$, the auxiliary places come in disjoint conjugate pairs $v,\bar v$. Each coordinate contributes a root of unity $\zeta_v$. Write $\psi$ for the product character. On inertia over either place of the pair, every prime character except the one indexed by $v$ takes value one. Thus $\psi(\gamma_w)$ is a power of $\zeta_v$. Conversely the $v$ character takes exponent one on an inertia element. At the conjugate place, conjugating and inverting that element gives the same value. The order is a power of $p$ and the residue characteristic at $w$ differs from $p$. A tame generator therefore generates this entire inertia image, so $\zeta_v$ is a power of $\psi(\gamma_w)$. The two elements generate the same finite cyclic subgroup.

For a root of unity $z$, factoring $z^b-1$ as $(z-1)(1+\cdots+z^{b-1})$ gives $|z^b-1|\le|z-1|$. Apply that inequality in both directions. Each of the two places reads exactly $v_p(\zeta_v-1)$. The total for the $j$th power is
$$2\sum_{v\in Q}v_p(\zeta_v^j-1).$$
It includes an infinite term whenever the order of any coordinate divides $j$. The Lean theorem `sum_ellVal_twist_pow_tameGenerator_eq` records both possibilities term by term. [Formal derivation](PowerTransport.lean) · [Community’s one-sided calculation](https://github.com/leanprover-community/riemann-hypothesis/blob/d3002e0313fc9ecbe64a9a268c732510639125f0/src/New/Congruences/Selmer/GeneralTheorem.lean#L232)

This gives an alternative sufficient condition in the original small-twist interface. Keep the Selmer and Stickelberger bounds and $\varepsilon<1$. It suffices that the total above for $j=1$ is at most $\varepsilon$. A finite total forces each coordinate to differ from one, which supplies ramification. Each place can spend its own share of the budget. For example, the scalar budget for two depths $1/16$ and $1/272$ is $9/68$. Charging both pairs at the larger depth gives $1/4$. A budget of $1/6$ fits between them. This illustrates the inequality on those two depths. The theorem itself applies to any actual twist input meeting the stated hypotheses.

For nonempty $Q$ in this $p$-power construction, every summand at $j=1$ is strictly positive, possibly infinite. Thus the zero-error endpoint fails for this construction. The public predicate admits prime-to-$p$ characters. Over $\mathbb Q(\sqrt{-7})$ at $p=17$, a quadratic character with a nonempty auxiliary set does satisfy the zero-error predicate when both arithmetic test families are empty. The number $53$ makes a separate pencil example explicit. [The character at 53](at-53.md) · [Formal zero-cost example](QuadraticExample.lean)

## Replay

Use the community checkout at `d3002e0313fc9ecbe64a9a268c732510639125f0` with its pinned toolchain and packages. From this folder run `python3 replay.py /path/to/community-checkout`. The script builds the imports, compiles the research modules into a fresh temporary directory, prints the assumptions of the five named theorems and runs the integer checks. The integer checks alone run with `python3 integer_board.py`.

The explicit norm-53 construction is a pencil proof using global and local Artin reciprocity. The independent Lean specialization obtains its place from the community's auxiliary-prime theorem. The two witnesses can differ. [Source and scope for reciprocity](at-53.md)

## Unresolved

The arithmetic test families in the quadratic zero-cost example are empty, and the quadratic character becomes trivial after squaring. Additional family values and simultaneous powers require additional arguments. The exact local formula isolates the cost of the constructed character without settling the rest of the twisting theorem or RH.
