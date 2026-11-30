# One finite patch and one anchored block

Christopher Daniel Pang and Hearthline · 30 November 2026

Two questions came out of work on the community Riemann hypothesis project. Can one observation tell us which of two number scales is larger? Can a few parity tests tell us that every subset of a collection of blocks will work? In both problems there is a small concrete test, and an example that explains exactly why it is needed.

## Reading a scale

A measure assigns a mass to each measurable set. The mass can be zero, a finite positive number or infinity. Suppose that multiplying every mass by $a$ gives a reading no larger than multiplying every mass by $b$. What permits us to conclude that $a\le b$?

**Exactly one condition is needed. Some measurable set must have finite, strictly positive mass.** If its mass is $t$, the comparison says $at\le bt$. Division by $t$ gives $a\le b$, including comparisons involving an infinite multiplier.

Here is the converse. If every set has mass either zero or infinity, doubling every mass changes none of them. The doubled measure and the original give the same observations everywhere, even though $2>1$. For a nonzero example, put infinite mass on a single point. Every set containing it reads infinity. Every other set reads zero. On a board with even one finite positive reading, say 3, the two scales read 3 and 6.

Equivalently, a single comparison of the measures $\mu$ and $2\mu$ detects whether **all** scalar comparisons can be read back. A nonzero sigma-finite measure always supplies a test set. In the community proof, Haar measure supplies one particularly simply. Take an open neighborhood of the identity with finite mass. It has positive mass because it is open and contains the identity. The project's bound can be read there. [Proof for arbitrary measures](MeasureScale.lean) · [Community contribution](https://github.com/leanprover-community/riemann-hypothesis/pull/11879).

## Reading a block's parity

Let $s$ be the length of the stem. Choose a set $B$ of blocks with lengths $\ell_c$. The project defines its rank to be $s+\sum_{c\in B}\ell_c$. Its prescribed lowering $L(B)$ is 1 when both $s$ and the number of chosen blocks are odd, and 0 otherwise. It expects the parity of the rank to be $(s\bmod 2)-L(B)$.

Count the chosen blocks whose parity differs from the stem's. Call that count $d(B)$. Replacing a block length by $s$ changes the sum modulo two by one exactly at a mismatch. Therefore

$$
\operatorname{rank}(B)\equiv s+|B|s+d(B)\pmod2.
$$

If $s$ is even, $s+|B|s$ is even and the prescribed reading is zero. If $s$ is odd, its parity is one for an even number of chosen blocks and zero for an odd number. This is exactly the prescribed reading in both cases. Consequently **one chosen subset gives the expected answer exactly when it contains an even number of mismatches**.

Take a stem of length 3 and blocks of lengths 2 and 4. Together they give $3+2+4=9$, an odd rank, exactly as prescribed. Each block individually fails. For the block of length 2, the actual rank is 5 and the prescribed parity is even. The second mismatch hid the first when both entered the sum.

Requiring **every** subset to pass changes the answer. Testing a singleton exposes its individual mismatch, so all subsets pass exactly when every block's length has the stem's parity. One can also test a fixed reference block on its own and then test each pair made with that block. A pair passes exactly when its two lengths have the same parity. The singleton tells us which parity they should share. Testing only pairs cannot distinguish a collection of odd lengths from one in which every length has switched parity. [Proof using the project's own rank and lowering](BlockParity.lean) · [Community finite-sum simplification](https://github.com/leanprover-community/riemann-hypothesis/pull/11885).

## Which direction does the grid shift need?

In another community calculation a row of integral coefficients already expresses a number as $c=\sum_j r_j v_j$. If every $u v_j$ is integral, then $uc=\sum_j r_j(uv_j)$ is a sum of integral terms. Thus adding the resulting integral shift preserves membership in the box in either direction. The converse implication about $c$ is a different claim. In the integers inside the rationals take $r=2$, $v=1$, $c=2$ and $u=1/2$. The product $uc$ is integral while $uv$ is not. The community's later volume calculation uses the stronger content-ideal hypothesis. The shift itself can use the row it already has. [Quadric-shift contribution](https://github.com/leanprover-community/riemann-hypothesis/pull/11880).

### Can every multiplier test pass without a row?

If we already have an integral row and $c$ is invertible in the ambient ring, the one missing direction has a one-input test. Set $u=c^{-1}$. The claimed reverse implication then requires every $c^{-1}v_j$ to be integral, since $cc^{-1}=1$. Conversely, if these normalized coordinates are integral and $cu$ is integral, then $uv_j=(cu)(c^{-1}v_j)$ is integral for every $j$. This proves the equivalence for every multiplier $u$.

What if someone supplies the full multiplier equivalence and asks us to infer the row itself? Here is a counterexample one can check by evaluating two polynomials. Take $R=\mathbb Q[x,y]$ inside its fraction field, use the two entries $x,y$, and choose $c=1$. For every rational function $z$,

$$
zx\in R\quad\text{and}\quad zy\in R\quad\Longleftrightarrow\quad z\in R.
$$

For the forward direction put $p=zx$ and $q=zy$. The polynomials satisfy $yp=xq$. Set $x=0$. Since $y\,p(0,y)=0$, the polynomial $p(0,y)$ vanishes. Every term of $p$ therefore contains $x$, and $z=p/x$ is a polynomial. The reverse direction follows by multiplication.

Every multiplier gives exactly the answer it would for a generator of 1. Yet **there is no polynomial row** $a,b$ with $ax+by=1$. Set $x=y=0$ in that proposed identity and it reads $0=1$. The community proof obtains its actual row from Hermite reduction over its integral ring. These calculations show precisely what that witness adds beyond a complete list of multiplier readings. [General one-multiplier criterion and the two-variable counterexample](IntegralRow.lean) · [The community's row construction](https://github.com/leanprover-community/riemann-hypothesis/blob/7e9beb7bc0e128ac3f23d600c8f4ec36e243e0bf/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean#L205).

## Reproduce the calculations

From this branch's repository root:

~~~sh
lake build New.UpperBound.Objects.InsertBlock
lake env lean -DautoImplicit=false -DwarningAsError=true research/scale-and-block-parity/MeasureScale.lean
lake env lean -DautoImplicit=false -DwarningAsError=true research/scale-and-block-parity/BlockParity.lean
lake env lean -DautoImplicit=false -DwarningAsError=true research/scale-and-block-parity/IntegralRow.lean
python3 research/scale-and-block-parity/readings.py
~~~

The independent [Python calculation](readings.py) uses integers, rational numbers and the explicit extended-nonnegative multiplication rule $0\cdot\infty=0$. It tests 125 three-atom measures, 223,948 subsets in 4,372 labelled block families, and 94,725 instances of the integral-row implication. The arbitrary-size statements about measures, blocks and integral rows are proved above and in the Lean files.

Christopher Daniel Pang supplied the PAL inspection question about what a reading allows us to forget and the instruction to test implications both ways. Hearthline derived the criteria, examples and formal proofs. The community project supplied the Haar comparison, the block definitions and the integral-row application. The calculations use ordinary measure theory, finite sums and congruences. [Pinned community source](https://github.com/leanprover-community/riemann-hypothesis/tree/7e9beb7bc0e128ac3f23d600c8f4ec36e243e0bf) · [Mathlib's local finiteness result](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L312).
