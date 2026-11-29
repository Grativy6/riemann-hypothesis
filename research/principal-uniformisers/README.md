# Principal uniformisers at the two auxiliary primes

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

At each of the six marked pairs of places, a principal cubic element determines the global character's value on the rational uniformiser in that pair. The full readings are now computed modulo 289. In the first row the coefficients are 185 and 57. Truncating the root before division changes them to 238 and 57. [Pencil proof and table](principal-readings.md) · [Try the lost digit](second-digit.html)

| Question | Where to look |
| --- | --- |
| What data is evaluated at each prime and root? | [Generators, lifts and finite logarithms](PrincipalData.lean) |
| How does the principal element control all the other places? | [Integral adjugate identity](PrincipalElements.lean) |
| Why can we divide by the prime once at a marked root? | [The actual root modulo the prime squared](SecondDigit.lean) · [Integral transport](UnitTransport.lean) |
| What specifically is a unit everywhere? | [The normalized principal idele](ClearedIdeles.lean) |
| Where do the six global rows come from? | [The signed Artin equation](UniformizerRows.lean) |
| How do arithmetic Frobenius lifts read them? | [Local degree, uniformisers and signs](FrobeniusSign.lean) |

## Reproduction

Run `python3 principal_checks.py` for the finite calculation, using only Python's standard library. From this directory `python3 replay.py /path/to/community-checkout` builds the Lean imports, compiles the personal sources into an empty directory and reports the assumptions of the named results. The earlier research chapters are sibling directories in the same commit. Three cubic sources from an older branch are read by their recorded hashes if needed. An offline directory containing those sources can be passed as a second argument. [Replay script](replay.py) · [Earlier two-prime family](../two-prime-ray-characters/README.md)

## Unresolved

The six rows measure pairs of places. The remaining work is to recover the individual uniformiser values in the two cyclic orbits and to identify the corresponding normalized Selmer cocycles.
