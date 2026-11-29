# Paired precision in the Selmer descent

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

A single list of exceptional slopes works at two neighbouring uniformizer levels. Across $e$ levels the maintained descent can charge $2r\lceil e/2\rceil$ exceptions for a rank-$r$ datum. In the explicit two-prime example we also determine the whole untied module. Two residue classes really are necessary at one level before either prime is tied. Imposing a tie at the other prime eliminates these exceptions on the named allowance. [Pencil proof](paired-precision.md) · [Interactive board](paired-board.html)

| Question | Source |
| --- | --- |
| Why can two levels share one polynomial? | [Compatible lattice lifts](https://github.com/Grativy6/riemann-hypothesis/blob/21a62575ca7756eee13e80c643128c99908f738e/src/Lib/General/Algebra/PairedTilting.lean) · [Actual coefficient injections and counting](https://github.com/Grativy6/riemann-hypothesis/blob/21a62575ca7756eee13e80c643128c99908f738e/src/New/Congruences/Selmer/Tilting.lean) |
| Where does the smaller field enter the application? | [Strict descent](https://github.com/Grativy6/riemann-hypothesis/blob/21a62575ca7756eee13e80c643128c99908f738e/src/New/Congruences/Selmer/Descent.lean) · [Coefficient-field choice](https://github.com/Grativy6/riemann-hypothesis/blob/21a62575ca7756eee13e80c643128c99908f738e/src/New/Congruences/Selmer/TwistingTheorem.lean) |
| Can the exceptional residues really rotate from level to level? | [Visibility of each generator](DepthWitness.lean) · [Exact finite tests](paired_checks.py) |
| How are arbitrary classes recovered, including previously unmeasured classes? | [Normalized restriction and strict local condition](KernelLocal.lean) · [The normalizing place over 5](BadPlaces.lean) · [Matching inertia](MatchingInertia.lean) · [Gluing components](AdelicGluing.lean) · [Full reverse inclusion](FullRay.lean) |
| What measures the actual exceptional directions? | [Image and kernel length identities](ImageBalance.lean) · [Coordinates on the full module](FullReadout.lean) · [Two necessary unit residues](ActualExceptions.lean) |
| What happens when both primes have tests? | [Both actual Frobenius lifts](BothPrimes.lean) · [The commutator with determinant 50](Fifty.lean) · [The actual tied module and the conditional slope comparison](ActualTwoPrime.lean) |

Run `python3 paired_checks.py` from this directory for the finite arithmetic. It imports the earlier principal-uniformizer calculation from its sibling directory. Run `python3 replay.py /path/to/community-checkout` to rebuild the personal proofs into a fresh object directory. A second argument can supply the three hash-pinned cubic predecessor files offline. The replay identifies the original and paired versions of the coefficient-field condition. For the paired version, it copies two pinned predecessor files and adapts just their final numerical proof using a checked implication. [Replay driver](replay.py) · [Compatibility implication](LegacyRoomCheck.lean)

The companion calculation moves the mark to **every** closure place over either prime. Each individual reading leaves one free coordinate. For two given zero-slope auxiliary records, adjusting the later Frobenius fills exactly one row in the table of character readings. [Moving the mark and the lift](marks-and-lifts.md)

## Unresolved

The two-prime exclusion for arbitrary finite slopes uses the two specified closure places. The zero-slope result now allows every closure place above either prime. The cross-prime value for the project’s canonically normalized character and neighbourhood compatibility at nonzero slopes remain open. The extremal towers concern compatible finite modules.
