# The tame selector and the two conjugate ties

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

The earlier slope-changing example allowed a free change of Frobenius. The community's first tied prime has slope zero, and every later prime requires the auxiliary character to vanish on its selected Frobenius. At coefficient precision covered by that character, admissible replacements preserve both conjugate readings and the actual tied Selmer submodule. At the named split prime the paired equations also distinguish ordinary slopes from slopes in the full coefficient ring. [Pencil proof](selector.md) · [Explore the choices](selector-board.html)

| Question | Source |
| --- | --- |
| What forces the exponent to be the selector digit? | [Joint tame quotient](TameRatio.lean) · [Actual tied modules](TiedStability.lean) · [Twisted point and geometric sum](AtTwistedPoints.lean) |
| Which global objects give the local readings? | [Base decomposition group](BaseAtAuxiliary.lean) · [Single-place digit](LocalCoefficient.lean) · [The chosen tame generator](CanonicalUnit.lean) |
| How does the conjugate inverse carry the data? | [Root reflection](ComplexReflection.lean) · [Reflected ray character](ReflectedCharacter.lean) · [Paired equations](PairedEquations.lean) |
| Which slopes kill or preserve a mode? | [Eigenbasis over the coefficient ring](PairSpectrum.lean) · [Integer test and extension-slope witness](SlopeScope.lean) |
| Which first primes eliminate this ray family? | [Zero intersection over either supported prime and redundant first tie off support](FirstTie.lean) |
| Where does one more power of 17 change the conclusion? | [Explicit finite affine cocycle](PrecisionBoundary.lean) |

Run `python3 selector_checks.py` for the independent finite calculations. The script loads the earlier principal-element and rotation programs in the sibling research directories. Run `python3 replay.py /path/to/community-checkout` to rebuild the required personal sources and the new chapter into a fresh object directory and inspect the named results. An optional second argument supplies the three hash-pinned predecessor files offline. [Replay driver](replay.py) · [Previous one-place result](../two-probe-selmer/README.md)

## Unresolved

For the two particular rational primes, compute the numerical calibration of a full admissible auxiliary tuple, including its cross-prime selectors, prescribed neighbourhood and assignments to the distinguished and later roles.
