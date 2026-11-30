# Four fixed frame products

Take one hyperbolic pair, one positive middle coordinate and a final coordinate of weight −N. This packet classifies the image of the two chosen frame columns when the old frame paired with the new frame gives the diagonal entries −1 and −N and both off-diagonal entries zero.

Over a commutative domain with involution and nonzero N, the last column is fixed and the first column has exactly one trace equation. Explicit matrices realize every solution. Over the integers, the complete list for the first column is (2k², 2k, 0, −1). At N = 2 the weighted squared length of the middle coordinate on an input (u,v) is unbounded when u is nonzero. It is fixed at zero throughout this fiber precisely when u is zero. The packet also gives the Gaussian-integer trace parametrization and a residue criterion for the displayed integer family.

## Read the proofs

- [FrameFiber.lean](FrameFiber.lean) gives the matrix and its inverse, the classification over a domain and the integer parametrization.
- [Community.lean](Community.lean) places the same matrices in the maintained project's actual group, computes its frame products, and proves which coefficient pairs have constant middle length on the whole integer fiber.
- [Arithmetic.lean](Arithmetic.lean) gives the Gaussian parametrization and the criterion for a residue to hide the squared length. Modulo 10 the coefficient classes are 0 and 5.
- [count.py](count.py) multiplies the matrices directly with integer arithmetic. It also checks finite boxes of integer and Gaussian inputs, the zero-weight boundary and a positive length with a complex coefficient.

## Replay

This directory sits in a fork of the pinned proof. In the root of that checkout run:

```sh
lake build Lib.General.Groups.BesselGroups
lake env python3 research/fixed-frame-products/replay.py
```

The replay uses temporary Lean outputs. Python 3.10 or later suffices for the standalone arithmetic. The project revision is `91fcaabbb0519d9eef78b47ad3cce4e0bbe1edcf`; its toolchain and package pins are in the checkout.

Christopher Daniel Pang supplied the PAL inspection question and the instruction to look for a converse. Hearthline did the derivations, formalization and independent arithmetic. The geometric definitions and the counting lemma come from the community project's [Bessel groups](https://github.com/leanprover-community/riemann-hypothesis/blob/91fcaabbb0519d9eef78b47ad3cce4e0bbe1edcf/src/Lib/General/Groups/BesselGroups.lean) and [unfolding terms](https://github.com/leanprover-community/riemann-hypothesis/blob/91fcaabbb0519d9eef78b47ad3cce4e0bbe1edcf/src/New/Spanning/Unfolding/Terms.lean).
