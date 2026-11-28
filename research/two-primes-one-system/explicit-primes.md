# An explicit pair over the field of square root of −7

At level $289=17^2$, one can supply the two auxiliary characters directly. The following integers determine both residue maps. The accompanying Lean example obtains suitable places by existence at each level. This calculation identifies two specific places for the level-289 paper argument.

Write $E=\mathbb Q(\sqrt{-7})$ and $\omega=(1+\sqrt{-7})/2$, so $\mathcal O_E=\mathbb Z[\omega]$ and $\omega^2-\omega+2=0$. The norm of $u+v\omega$ is $u^2+uv+2v^2$. In the complex plane, round the coefficient of $\omega$, then round the remaining real part. The squared error is at most $7/16+1/4=11/16<1$. Applied to a quotient this is Euclidean division. Each fractional ideal is consequently principal. The norm equation $(u+v/2)^2+7v^2/4=1$ gives units $1,-1$.

## Prime data at level 289

|  | First place | Second place |
| --- | ---: | ---: |
| Prime norm $q$ | 2,869,771 | 12,622,943 |
| $k=(q-1)/289$ | 9,930 | 43,678 |
| Generator $\pi$ of $P=(\pi)$ | $1361+450\omega$ | $1713+1814\omega$ |
| Image of $\omega\bmod P$ | 261,465 | 3,124,421 |
| Generator $g$ of $\mathbb F_q^\times$ | 2 | 5 |
| $g^k\bmod q$ | 1,342,354 | 7,739,729 |
| Prime divisors of $q-1$ | 2, 3, 5, 17, 331 | 2, 17, 21,839 |

For each column the norm of $\pi$ is $q$. Reducing $\omega$ to the displayed value kills $\pi$ and satisfies $\omega^2-\omega+2=0$. The conjugate root differs, so $P\ne\bar P$. Trial division proves both norms prime. To check the chosen generator, for each prime $r\mid q-1$ calculate $g^{(q-1)/r}\bmod q$. Each value differs from one. Finally $17^k\equiv1\bmod q$ in both columns. The program reproduces the bounded search and all these tests with integer arithmetic. [Finite calculation](board.py)

Define the additive character of the residue multiplicative group by $d(g^t)=t\bmod289$. It is onto. Its kernel consists of the residues $u$ with $u^k=1$, so $d(17)=0$. Also $d(-1)=0$ since the target has odd order. Neither $k$ is divisible by 17. Both local residue groups have exactly two factors of 17 in their orders.

## Giving the residue maps their global characters

For a finite idele $s$, choose a generator $c$ of its fractional ideal $\prod_w w^{v_w(s_w)}$. The quotient $s_P/c$ is a unit at $P$. Define
$$
 \eta_P(s)=d\big(\mathrm{red}_P(s_P/c)\big).
$$
The choice of generator only changes this expression by $d(\pm1)=0$. The map is multiplicative-to-additive, is trivial on principal ideles, and has open kernel. It kills the everywhere-unit ideles whose $P$-component is congruent to one.

The prime 17 is inert in $E$, since the discriminant $-7\equiv10\bmod17$ is a nonsquare. If $s$ is a unit off the place over 17 and congruent to one at $P$, its ideal has generator $17^n$ for some $n\in\mathbb Z$. Consequently $\eta_P(s)=0$, using the separate test $d(17)=0$ above. This provides the full local condition on the idele character in `IsFromU1`. [Project definition](https://github.com/leanprover-community/riemann-hypothesis/blob/7a0dca4ee4200e3f050c4b349a6e4b0ef88a0956/src/Lib/GaloisRep/Main/SelmerModules.lean#L119)

Now evaluate $s\mapsto\eta_P(s/\bar s)$. Extend it trivially at the complex place. It factors through the idele class group and is onto $\mathbb Z/289$, since a local unit with residue $g$ at $P$ maps to one. By global reciprocity and existence its finite quotient defines the character $\lambda_P$ on the absolute Galois group. Local reciprocity identifies the unit images with inertia. At $P$ the image is the whole cyclic group. At $\bar P$ it is the same group with inverse signs; off the pair the local units map to zero. This invocation of class field theory uses the open kernel, finite index, principal-idele triviality and local component compatibility. [J. S. Milne, *Class Field Theory*, version 4.03, Chapters I and V, especially V.5.3 and V.5.5](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=187)

Call the two characters $\lambda_1,\lambda_2$. An idele supported on the first place with residue $g=2$ has an inertia lift $g_1$ with $\lambda_1(g_1)=1,\lambda_2(g_1)=0$. Therefore every product character with coordinates $z_1,z_2$ reads $z_1$ at $g_1$. This supplies the single measurement used at every modulus by the system $[s/\bar s]-a[1]$.

## A genuine anchor outside the coefficient prime

Take $P_0=(5+2\sqrt{-7})$ of norm 53 and $S_0=\{P_0\}$. Obtain a quadratic character by the same idele construction using the quadratic sign modulo $P_0$. Here $-1$ and 17 are both squares modulo 53, since $23^2\equiv-1$ and $21^2\equiv17$. The residue 2 is a nonsquare. A local unit with that residue gives an inertia element $g_0$ at which the character is $-1$. This character, valued in 17-adic units, supplies the system’s twisting character. Its Euler-exponent list is empty and its group-ring value still depends on the tested character. The set $S_0$ omits the place over 17. [Earlier calculation at 53](https://github.com/Grativy6/riemann-hypothesis/blob/f120d16e9020cafb7faf3706fb6121d76be44643/research/prime-power-transport/at-53.md)

The finite auxiliary set $Q=\{P_1,P_2\}$ and its conjugates are disjoint from $S_0$. Use $s_0=4$, $r=1/16$, the base 17-adic coefficient ring, an empty Selmer index and one Stickelberger system. Its initial point is zero and its polynomial is $1+X_1-a$, so its initial valuation is its baseline $1/16$. At a root assignment the actual value is $z_1-a$. These give the required data of the two-place twist-polynomial object; in particular, both local characters are onto at the required modulus even when the first coordinate is later assigned only a seventeenth root. [Fields of the formal object](WitnessData.lean)

## What changes at the next level

At each of these two explicit places $v_{17}(q-1)=2$. The level-three auxiliary-prime supplier would require $q\equiv1\bmod17^3$, which both integers fail. Equivalently, a level-one tame local character at either place factors on units through $\mathbb F_q^\times$ and cannot have a quotient of order $17^3$. Thus increasing the allowed order in the all-level theorem may require different actual primes. At level two, even before reaching order one, the seventeenth power costs at least $1/4$ for the prescribed pair. [Fixed-frame cutoff](README.md)
