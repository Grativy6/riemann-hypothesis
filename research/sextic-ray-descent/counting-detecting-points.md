# Counting only the readings that can distinguish two inputs

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

The maintained proof bounds the length of a module of odd cocycles by evaluating them. There are two ways an estimate here can spend too much. It can count a cyclic factor that always gives zero, or it can count all the terms in a sum whose *one value* is the output. The two prime ranges in the proof exhibit one of each. [Community proposal #10252](https://github.com/leanprover-community/riemann-hypothesis/pull/10252)

## At small primes

Work first with a class killed by the coefficient prime $\ell$. If a generator of a cyclic quotient has order $m$, its reading $b$ satisfies both $mb=0$ and $\ell b=0$. When $\gcd(m,\ell)=1$, Bézout gives $b=0$. Retain the $c$ factors with $\ell\mid m$. Then $\ell^c$ divides the product of their orders, which divides the class number times the relevant idele index. For $C_6\times C_{289}\times C_5$ and a target of exponent 17, only the middle generator can vary. [Prime-factor selection](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/ClassField/Global/ExistenceTheorem.lean#L1005) · [Finite example](reading_counts.py)

The induction recovers higher $\ell$-power levels from the prime-torsion step. At that step the field needs to contain the $N$th roots and the $\ell$th roots of unity, and its cyclotomic level must exceed two. The smallest admissible integer $M$ is $\mathrm{lcm}(N,\ell)$ when that exceeds two, and four otherwise. Every candidate is a multiple of the least common multiple. In the exceptional case it is even and greater than two. For $N=\ell=17$ the old level $17^3=4913$ can be replaced by 17. [Level and count](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/Cyclotomic/DetectingModulus.lean)

Put $d=\varphi(M)$. The quotient estimate gives $\ell^c\le (2M)^{d(d+1)}\ell^{3d}$. For $N\le y$ and $\ell\le y^2$ it follows that $d+c\le 2y^6$. For instance, when $\ell\ge 2y$ use $2M\le\ell^2$, hence $c\le 2d(d+1)+3d$, and $d+2\le y^3$. The smaller-prime case uses $M+2\le2y^2$ and $2M\le\ell^{y+1}$, with $y=2$ handled directly. The same proof tracks the exceptional choice of level four. [Arithmetic inequality and cases](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/Cyclotomic/DetectingModulus.lean#L51)

There is a pencil check on the factor two. Set $y=N=7$, $\ell=47$. Then $M=329$, $d=276$, and $658^3\ge47^5$ since $14^3\ge47^2$. The raw inequality above permits $c=5d(d+1)/3+3d=128248$. Now $d+c=128524>7^6=117649$. Replacing $2y^6$ by $y^6$ needs information beyond that inequality. This example tests an inference about the bound. The number of points needed by a particular cocycle could be much smaller. [Exact arithmetic](reading_counts.py)

## At large primes

An odd component is evaluated by forming a weighted sum over residue classes. Once the character and test index are fixed, that weighted sum is one linear map into the coefficient module. If all these maps together are injective, the length estimate pays for their outputs. In $\mathbb F_{17}^2$, $x+y$ alone vanishes on every $(a,-a)$. Using $x+y$ and $x-y$ distinguishes all 289 inputs because 2 is invertible. The example uses two outputs and four summands. Evaluating the sums still requires their inputs. [Linear detection lemma](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/General/Algebra/FittingIdealsAndLengths.lean#L345) · [Odd-character calculation](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/Cyclotomic/OddSha.lean)

Across the two ranges $y^7$ suffices. For the uniform integer bounding these lengths, put $T=N+t+3$. Its upper bound changes from $2^{4T^{27}}h_E$ to $2^{4T^{14}}h_E$. The auxiliary prime-triangle term changes from $y^{22}h$ to $y^9h$. These are bounds for intermediates in the maintained derivation. The final negligibility argument already absorbs the older bounds in a power of 2000. The upstream reviewer identified the general linear-map lemma as useful independently and left adoption of the full change to the maintainers. [Uniform bound](https://github.com/Grativy6/riemann-hypothesis/blob/708ca6b2b7337861c7acefef5741acc726756922/src/Lib/Cyclotomic/OddSha.lean#L633) · [Review and downstream scope](https://github.com/leanprover-community/riemann-hypothesis/pull/10252#pullrequestreview-6101333654)

## Reproduce the finite checks

Run `python3 reading_counts.py` with Python 3. It enumerates the two extension examples, both weighted sums over all 289 inputs, the cyclic-factor example, and all 85 triples with $2\le y\le5$, $1\le N\le y$ and prime $\ell\le y^2$. The general inequalities are proved in the linked files.
