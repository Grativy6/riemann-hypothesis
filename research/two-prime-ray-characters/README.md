# Rotation at the two auxiliary primes

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

The three roots of the same cubic appear in two cyclic orders at each of the primes 2,869,771 and 12,622,943. Their local logarithms have a common rotation law. For the resulting family of local measurements, two numbers at the first prime determine the two at the second, and every first-prime pair is realized by a unique global character in that family. Modulo 17 the second pair is `(2Z, 10Z − W)`. [Pencil proof and tables](rotation-and-transfer.md) · [Try the two directions](two-orbit-board.html) · [Global theorem](TwoFreeReadings.lean)

The published coefficient formulas already had a direct finite proof. The step supplied here realizes the rows on the original places of the named sextic field, proves the rotation for those local maps, and returns through the global ray-character criterion. A valuation character at one of those same places shows exactly where the criterion stops. [Earlier arithmetic](../selmer-length-at-seventeen/CrossReadings.lean) · [The explicit global units](../sextic-ray-descent/five-explicit-units.md) · [Uniformiser boundary](UniformizerBoundary.lean)

| What to inspect | Source |
| --- | --- |
| Root order and the shared discriminant sign | [Two prime frames](AuxiliaryFrames.lean) · [One global sign](QuadraticOrientation.lean) |
| Six rational embeddings at each prime | [Both Hensel arguments](TwoPrimeEmbeddings.lean) |
| Extracting a residue log of order 289 | [Local homomorphisms](LocalLogs289.lean) |
| Reading the original local tuples and identifying the individual places | [Semilocal product](PlaceBlocks.lean) · [Single-place factorization](SplitPlaces.lean) |
| How the two index directions affect the weights | [Cubic orbits](WeightedOrbits.lean) |
| Local readings on the actual root units | [The pair of characters](PairCharacters.lean) |
| Compatibility over every coefficient ring receiving the indicated scalars | [Transfer over Z/289](CompatiblePair.lean) |
| Reconstructing four local coefficients, then two free parameters | [Probes](PrimeProbes.lean) · [Two free readings](TwoFreeReadings.lean) |

## Replay

Run `python3 replay.py /path/to/community-checkout` from this directory. The script builds the required package modules, compiles the research import graph into a fresh empty directory, reads the assumptions of the named results, and repeats the finite arithmetic. The previous chapters are sibling directories in the same commit. Three earlier cubic sources are checked against their pinned hashes. An offline directory containing those three files can be supplied as a second argument. `python3 orbit_checks.py` runs the integer calculation alone. [Research replay](replay.py) · [Finite arithmetic and the wrong-direction control](orbit_checks.py)

Christopher Daniel Pang's PAL question about keeping a measurement in its original frame motivated checking the positive and negative orders separately. The finite ideles, local symbols and Selmer definitions come from the community project. Tau Ceti supplies the semilocal completion isomorphism and the algebraic factorization through one local place. The prior chapters identify the field and global units.

## Unresolved

For a selected local uniformiser, identify its **global** reading through appropriate principal elements. This uses their valuations and the unit parts seen modulo the square of each prime. The resulting character on the cubic kernel must then be related to the remaining normalized Selmer conditions over the quadratic base. [Earlier Frobenius arithmetic](../selmer-length-at-seventeen/frobenius-rows.md)
