# A quadratic that reads the Selmer length at seventeen

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

The two original auxiliary primes of norms **2,869,771** and **12,622,943** support two independent residual cocycles together. We can now give the full normalized Selmer length for **every one of the $289^2=83{,}521$ root assignments** in this fixed cubic example. Let $\psi$ be the resulting twist. The main measurement is

| Order of $\psi$ | Number of root assignments | Normalized divisible Selmer length |
| ---: | ---: | ---: |
| 289 | 83,232 | $1/136$ |
| 17 | 288 | $1/8$ |
| 1 | 1 | $4$ |

[Try the two-prime board](length-board.html)

This settles the outstanding $1/6$ question on the original two primes. On the mixed input $(a^2,b)$, for $a$ primitive of order 17 and $b$ primitive of order 289, the local cost is $9/68$, the system reading has valuation $1/16$, and the Selmer length is exactly **$1/136$**. All three constraints pass. [Pencil proof](next-layer.md) · [What was previously unresolved](https://github.com/Grativy6/riemann-hypothesis/blob/eb3fbbe4cb2873f84561126f7dc7810238089d73/research/cubic-selmer-residue/README.md)

## What stops the next layer

At the first prime a residual direction has two readings $(Z,W)$. On the local uniformizer, those same data read $(15Z+6W,\,2Z+W)$. The entries come from principal elements and discrete logarithms at the two primes. If a nonzero direction survived the next layer, the matrix giving that second reading would either have an eigenvalue $t$ in the seventeen ordinary residues, or the nonzero cross-reading 14 would have to vanish. The eigenvalue equation would give $(2t-16)^2=6\bmod17$. Squaring the residues from 0 through 8 produces $0,1,4,9,16,8,2,15,13$. The value 6 is missing. Both directions survive down to the depth of a primitive root, and neither can continue beyond it. At order 289 each therefore contributes exactly $1/272$. [Where the entries came from](frobenius-rows.md) · [Local lifting equation](LocalReading.lean)

## The polynomial for the datum slot

For coordinate roots $x,y$ put $X=x-1$ and $Y=y-1$. One polynomial with coefficients in the ordinary integers gives all three rows in the table:
$$ \boxed{P(X,Y)=17^4+8X^2+11XY+9Y^2.} $$
Its quadratic part is the first-prime Frobenius determinant reduced modulo 17. At a nontrivial input write $x=u^i$ and $y=u^j$, with $u$ primitive of the larger order. Dividing $X,Y$ by $u-1$ leaves geometric sums reducing to $i,j\bmod17$. At least one is nonzero, so the quadratic of these two sums is a unit. Thus its valuation is $2v_{17}(u-1)$, smaller than 4. Adding $17^4$ leaves that valuation intact. At $(X,Y)=(0,0)$ the constant itself gives valuation 4. [Quadratic calculation in a DVR](HonestPolynomial.lean) · [All bounded root cases](RootTable.lean)

This supplies an explicit nonconstant datum polynomial for the project's **TwistPolynomials** object at $N=2$, with its two actual exponent characters, one cubic datum and one measuring system. The system polynomial is $1+X-a$. Its initial point is zero. For the datum choose the initial point $(a-1,0)$, whose coordinate depths are $1/16$ and infinity. Here $v(P)=1/8\le4(1/16)$, within the allowed starting budget for $s_0=4$, $r=1/16$ and $\beta_T=0$. At honest roots its value gives the exact length, stronger than the one-sided inequality required when the valuation is below $\beta_T+1$. A proposed constant-one bound already fails at the origin. The distinct universal predicate **BoundsSelmer** also tests arbitrary points over arbitrary DVR maps. At the required precision $17^2$ the same quadratic also bounds all those points. Their finite lengths equal $2\min(v_A(X),v_A(Y),2v_A(17))$. The proof needs Frobenius measurements from both primes to allow directions in an arbitrary residue field. [Universal finite-precision proof](arbitrary-points.md) · [Two-prime determinant test](TwoPrimeDetector.lean). [Packaging the root table in the real datum slot](ReadoutFrame.lean) · [Project definitions of both predicates](https://github.com/leanprover-community/riemann-hypothesis/blob/d1a410f7e8ff5acdddead5b7dc1681da40735781/src/New/Congruences/Selmer/Line.lean)

## Flip the two roots

Set $a=b^{17}$. At exponent $j$ the system measures the first powered coordinate minus $a$. The budget is $1/6$ for the local total and Selmer length, and $1/16+1/6$ for the system valuation.

| Coordinates before powering | $j$ | Local total | System valuation | Selmer length | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| $(a^2,b)$ | 1 | $9/68$ | $1/16$ | $1/136$ | Pass |
| $(a^2,b)$ | 9 | $9/68$ | $\infty$ | $1/136$ | System fails |
| $(b,a^2)$ | 1 through 16 | $9/68$ | $1/272$ | $1/136$ | All pass |
| $(b,a^2)$ | 17 | $\infty$ | $\infty$ | $1/8$ | Local and system fail |
| Either | 289 | $\infty$ | $1/16$ | $4$ | Local and Selmer fail |

For any allowed coordinates, the seventeenth powers have orders at most 17 and the four tame terms already cost at least $1/4$. Thus **16 is the sharp final exponent of a passing initial run on the original primes with the nonempty datum**. At the reversed mixed input the same roots work throughout that run. [All 289 powers of the two assignments](mixed_depth.py) · [Local and system costs](https://github.com/Grativy6/riemann-hypothesis/blob/b28175bbf3e59b185ee6947dc1d17e9f4188fad8/research/two-primes-one-system/README.md)

## What went back to the community proof

Ribet’s finite-coefficient cocycles modulo any nonzero $a$ have the same length as the $a$-torsion in the divisible-coefficient cocycles. If that finite length is strictly below $v_O(a)$, it equals the entire divisible length. The maintained main-summand argument can therefore choose the first power of $\ell$ whose valuation exceeds its bound. In a ring with $v_O(17)=272$ a length budget of 45 already lies below the first power of 17. The previous general choice used the forty-sixth power for that budget. The strict inequality is sharp inside the Ribet definitions. For the two-by-two unipotent shear on the integers, evaluation at the generator identifies the cocycle module with the entire coefficient module. At equality the finite quotient can still miss the next layer. [Genuine boundary case](RibetBoundary.lean) · [Community PR #10056](https://github.com/leanprover-community/riemann-hypothesis/pull/10056)

## Reproduction and scope

The pencil argument combines the specific cubic field, its class-number bound and the explicit local Artin maps. The Lean modules prove the finite modular certificates, the tame first-order equation, the test excluding an additional coefficient layer, the basis calculation over finite coefficient algebras, and the polynomial valuations. The identification of the concrete number field and ray group with those abstract hypotheses is on paper. The exhaustive Python check uses an independent expansion of the quadratic in $\mathbb F_{17}[\pi]/\pi^{35}$ at every pair of roots. The table of Selmer lengths follows from the global-to-local proof. [Local-to-global length criterion](ExactDepth.lean) · [Hensel and determinant replay](frobenius_rows.py)

From the root of this branch, run:

~~~sh
python3 research/selmer-length-at-seventeen/mixed_depth.py
python3 research/selmer-length-at-seventeen/frobenius_rows.py
python3 research/selmer-length-at-seventeen/replay.py .
~~~

The checkout uses community parent d1a410f7e8ff5acdddead5b7dc1681da40735781 and the reviewed changes for #10056, with Lean 4.37.0-rc1, Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 and TauCeti 2a9233e5be32675476ae438bef6f6dd4ba93eb64. Chris Pang’s PAL question was what a surviving reading could carry into the next layer. PECAN and PEA kept the permission to lift distinct from an actual lift, APCI kept the project’s fixed predicates in view, and SEED guided the pencil-sized square test. The cubic experiment and the preceding residual computation belong to the Pang–Hearthline research line. The maintained proof supplies its Selmer and twisting definitions. The class field and valuation results used here have their classical attributions in the two companion notes. [Research history and corpus](https://github.com/Grativy6/rh_proof_redteam)
