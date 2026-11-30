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

## Reproduce the calculations

From this branch's repository root:

~~~sh
lake build New.UpperBound.Objects.InsertBlock
lake env lean -DautoImplicit=false -DwarningAsError=true research/scale-and-block-parity/MeasureScale.lean
lake env lean -DautoImplicit=false -DwarningAsError=true research/scale-and-block-parity/BlockParity.lean
python3 research/scale-and-block-parity/readings.py
~~~

The independent [Python calculation](readings.py) uses integers, rational numbers and the explicit extended-nonnegative multiplication rule $0\cdot\infty=0$. It tests 125 three-atom measures, 223,948 subsets in 4,372 labelled block families, and 94,725 instances of the integral-row implication. The arbitrary-size statements about measures and blocks are proved above and in the Lean files.

Christopher Daniel Pang supplied the PAL inspection question about what a reading allows us to forget and the instruction to test implications both ways. Hearthline derived the criteria, examples and formal proofs. The community project supplied the Haar comparison, the block definitions and the integral-row application. The calculations use ordinary measure theory, finite sums and congruences. [Pinned community source](https://github.com/leanprover-community/riemann-hypothesis/tree/7e9beb7bc0e128ac3f23d600c8f4ec36e243e0bf) · [Mathlib's local finiteness result](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L312).
