# Individual uniformisers at the two auxiliary primes

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

Nine pair sums leave one free offset. A quadratic principal element measures the sum of the three positive places. Its value is zero and a shift by one changes it to three. These two facts recover all twelve single-place Artin readings modulo 289 and fix the sign for the corresponding matched arithmetic Frobenius lifts. [Pencil calculation and coefficient table](individual-readings.md) · [Try an offset](orbit-offset.html)

| Question | Source |
| --- | --- |
| What can two decompositions of the same table change? | [Common offset](PairSumBoundary.lean) · [Cyclic coefficients](IndividualAlgebra.lean) |
| How are the nine entries and the separate triple measured? | [Global reading](GlobalReading.lean) · [Blocks of places](MarkedBlocks.lean) · [Rotations](RotatedGenerators.lean) · [Quadratic generator](QuadraticGenerator.lean) · [Unit residues](QuadraticUnits.lean) · [Triple sum](QuadraticSums.lean) |
| Which assumptions and which signs enter the individual values? | [Abstract character agreement](AlgebraicAgreement.lean) · [Actual representatives](IndividualReadings.lean) · [Numerical identities and characteristic-three control](NumericIndividual.lean) |

Run `python3 orbit_offsets.py` in this directory for the finite calculation. It uses the standard library and the integer routines in the preceding chapter. Run `python3 replay.py /path/to/community-checkout` to rebuild each personal Lean prerequisite and each new module in an empty output directory against the pinned project. A second optional argument supplies an offline copy of the three older cubic files identified by their SHA-256 hashes. [Replay driver](replay.py) · [Preceding chapter](../principal-uniformisers/README.md)

## Unresolved

The local evaluations now distinguish each place. The remaining descent to the normalized Selmer cocycle must account for conjugation by the quotient generator and for the local conditions.
