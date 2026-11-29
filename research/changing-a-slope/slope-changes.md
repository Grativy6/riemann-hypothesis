# What survives a change of slope?

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

Write two measurements on a board. A slope $s$ admits a pair $(x,y)$ when $x=sy$. At slope zero, $(0,1)$ gets in. At slope one, $(1,1)$ gets in. If the board has one position for the rule and we **replace** zero with one, $(1,1)$ belongs to the new line. If we **keep both** equations, only the origin belongs to both lines. This example already works with coordinates modulo 17. [Try it on the board](slope-board.html)

## The operation in the maintained proof

A Selmer class here is a locally constant cocycle with prescribed ramification and linear conditions. At a prime $P$ it has two tame readings and two Frobenius readings, one for each conjugate side. Write $T$ for the paired tame evaluation and $F$ for the paired Frobenius evaluation. These are linear maps. Keep the allowed ramification $R$ fixed. If the tie data at $P$ are updated, let $W$ be the module carrying every old tie **except the one at $P$**. Then the updated module is exactly
$$W_s=W\cap\ker(T-sF).$$
Every other index keeps its former datum. At $P$ the defining equation is $Tz=sFz$. Reading those two facts in reverse proves the other inclusion. The finite set in the community source is `J.erase P`. When $P$ is fresh, that set is just $J$. This identity uses the given evaluations as maps. It requires neither a fresh index nor a global auxiliary-prime theorem. [Reconstruction from the released definitions](TieAtPlace.lean)

There is a second operation in the descent. Adding a **fresh prime** also permits new ramification there. Suppose $P$ is away from the coefficient prime, its recorded inertia element is the chosen tame generator at the recorded place, and both $P$ and its mirror lie outside the old allowed ramification. At a coefficient level dividing a power of $\ell$, imposing slope zero means exactly that the two tame readings vanish. On inertia, the linear action is trivial and the cocycle law reduces to addition. A locally constant homomorphism on the compact wild inertia group has finite image of residue-characteristic power order. The receiving group is killed by a power of the different prime $\ell$, so that image is trivial. The remaining tame image is cyclic, and one generator detects it. Transport to a conjugate closure place introduces the correction $(1-\rho(ghg^{-1}))c(g)$ in the cocycle formula. It vanishes because the conjugate inertia also acts trivially. This restores the old ramification condition. Conversely, every old class was already unramified on both sides, so it passes both zero-slope equations. The two modules are equal at every such level.

Consequently an insertion aimed at one datum leaves the modules of every other datum, where the slope is zero, unchanged. If all initial slopes are zero, the total initial length equals the untied total. Full auxiliary compatibility still enters where the new tuple has to remain admissible for the *next* step. The algebra that compares lengths at the current prime needs the tame generator, freshness and the coefficient hypotheses. It can use the fixed element in the Frobenius slot with no separate assertion about that element's arithmetic action. [Community PR #11183](https://github.com/leanprover-community/riemann-hypothesis/pull/11183) · [Maintained descent before the change](https://github.com/leanprover-community/riemann-hypothesis/blob/450fa6a77a3526f227605c83aec24c1e6aa58de7/src/New/Congruences/Selmer/Descent.lean)

## The residue that survives both equations

For two slopes $s,t$, a class $z\in W_s$ also belongs to $W_t$ precisely when $(s-t)Fz=0$. Subtract the equations to get necessity. Add the zero term back to get sufficiency. Let
$$H=W\cap\ker T\cap\ker F.$$
Send a common solution to its Frobenius reading. The image is exactly the elements of $F(W_s)$ killed by $s-t$. Indeed, if $y=Fz$ for $z\in W_s$ and $(s-t)y=0$, that same $z$ already lies in $W_t$. The kernel of this map is $H$. It follows that
$$ (W_s\cap W_t)/H\ \cong\ \{y\in F(W_s):(s-t)y=0\}.$$
This works over an arbitrary commutative ring. It identifies the residue itself. The exact condition for $W_s\cap W_t=H$ is that the difference kills no nonzero element of the *realized image* $F(W_s)$. A unit difference is sufficient. Also, rank–nullity for module length gives $\operatorname{len} W_s + \operatorname{len}((T-sF)W)=\operatorname{len}W$, with no subtraction of infinite lengths. [Explicit quotient isomorphism and length identities](SharedTies.lean) · [Specialization to the actual tied modules](TieAtPlace.lean)

In the elementary board over $\mathbb Z/289$, the common points on the lines $x=sy$ and $x=ty$ number exactly $\gcd(289,s-t)$. Slopes zero and 17 both accept $(0,17)$. Its Frobenius coordinate is nonzero. This is what fails if distinct slopes are assumed to have an invertible difference. [Exhaustive finite checks](slope_checks.py)

## Two actual global classes at one place

Our earlier calculation supplies the paired evaluations at the marked positive place over 2,869,771 for the normalized ray family on the quadratic base $\mathbb Q(\sqrt{-7})$. Its coefficient level is $O/(17^2)$. Let $d$ be the actual generator digit, which is a unit, and $n$ the offset of the chosen arithmetic Frobenius. In the eigenbasis the two multipliers are $d+s(L-n)$ and $d+s(L'-n)$, where $L=105+75\xi$, $L'=105+75\xi^2$, and $\xi^2+\xi+1=0$. The factors $L-n$, $L'-n$ and $L'-L$ are all units. [Earlier diagonalization](../tame-selector/PairSpectrum.lean) · [Base and generator](../tame-selector/CanonicalUnit.lean)

Choose $s=-d/(L-n)$ and $t=-d/(L'-n)$ and lift them to $O$. The identity
$$(t-s)(L-n)(L'-n)=d(L'-L)$$
shows that $t-s$ is a unit. Both eigenvectors have the same first coordinate $68+247\xi$, a unit. The named global ray construction realizes each eigenvector by a cocycle in the *same* untied module. Each has a unit tame reading. Because $Tz=sFz$ on the direct side, its Frobenius reading is then a unit too, so its passing residue slope is unique. The two cocycles therefore witness noncontainment in opposite directions between the two actual singleton-tie modules. Within the normalized ray family their common solution is zero. This holds for every arithmetic lift at this marked place. [Both classes and their unique slopes](TwoSurvivingSlopes.lean) · [Incomparable tied modules](ActualReplacement.lean)

There are **two meanings of fresh** here. A position can be empty in the list of tests while its prime is already present in the list where ramification is allowed. Start with the actual two-prime allowance and an empty tie list. The marked prime already belongs to the allowance. Imposing its first equation pair at slope zero strictly shrinks the module. One of the unit-reading cocycles above was allowed before, and the new equation would require its nonzero tame value to vanish. This is a counterexample to replacing ramification freshness by freshness of the tie index. [Strict inclusion in the named global module](UntiedAllowance.lean)

The ramification allowance includes both rational support primes. The only imposed tie in the example is the marked one. Its canonical inertia element and its arithmetic Frobenius are genuine. The raw character slot can be filled arbitrarily because these two equations do not inspect it. A complete tuple used by the descent has additional character conditions.

## How many digits can a class carry?

Take either class $z$ with unit direct Frobenius reading and slope $s$. Multiply the entire class by $a$. At a new slope $v$, subtracting the direct equations gives $a(v-s)Fz=0$. The unit $Fz$ cancels. Conversely, $a(v-s)=0$ carries both equations through the multiplication. Thus the scaled class passes exactly at the slopes
$$s+\operatorname{Ann}(a).$$

At level $17^2$, the class $17z$ still has a nonzero tame reading. On an ordinary 289-position dial, multiplying 1 and 18 by 17 lands on 17 both times, while multiplying 2 by 17 lands on 34. In the integral domain $O$, $17^2\mid17(v-s)$ is equivalent to $17\mid(v-s)$. The surviving class therefore remembers its slope **exactly modulo 17**. More generally, in any integral domain, $p^{m+r}\mid p^r x$ is equivalent to $p^m\mid x$ for $p\ne0$. The existence of the named Selmer classes was established at level $17^2$. [Scaled reading and exact cancellation](ScaledReading.lean)

For the finite board take $(\mathbb Z/289)[T]/(T^2+T+1)$ and calibrate $d=1,n=0$. The unit class on one axis accepts only $41+42T$. Its multiple by 17 accepts 289 slopes, since each of the two coefficients has 17 lifts of its residue. The zero class accepts all 83,521. The conjugate axis gives the same counts, starting at $288+247T$. These finite counts are for the displayed quadratic ring. [Change the scale](slope-board.html) · [Replay the arithmetic](slope_checks.py)

Chris’s PAL question about carrying a distinction through a change of frame led us to keep the old position, new condition, ambient module and scale as separate inputs. The community supplied the Selmer definitions and the original forward bounds. The numerical specialization uses the earlier named ray characters and local calculations in this research branch.

## Unresolved

Which numerical calibration and slope choices occur in a specified full auxiliary tuple with all cross-prime conditions? Which classes outside this ray family belong to the common kernel $H$? A further question is whether both exceptional directions force exceptions in the descent’s length inequality on the full ambient module. That comparison also counts classes outside the two-coordinate ray family.
