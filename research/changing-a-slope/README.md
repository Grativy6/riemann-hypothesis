# Changing a slope in the Selmer descent

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

A fresh zero-slope prime leaves each unaffected Selmer group exactly where it started. Replacing a slope at an occupied position can instead exchange two incomparable groups. In the two-prime ray family, multiplying a class by 17 leaves a nonzero reading that determines the slope modulo 17. [Pencil argument](slope-changes.md) · [Interactive board](slope-board.html)

| Question | Proof |
| --- | --- |
| What remains when two slope tests both pass? | [Image torsion and the quotient by the common kernel](SharedTies.lean) |
| Which old tests survive an update in the maintained definition? | [Fixed ramification, length budget and overlap quotient](TieAtPlace.lean) |
| Can two classes choose different slopes at the same actual Frobenius? | [Two modes with invertible readings](TwoSurvivingSlopes.lean) |
| Can the resulting mathematical modules be incomparable? | [A witness in each direction](ActualReplacement.lean) |
| Does an empty tie slot make its prime fresh? | [A strict zero-slope cut when the old allowance already contains the prime](UntiedAllowance.lean) |
| How much slope information does multiplying by 17 erase? | [Exact annihilator and surviving congruence](ScaledReading.lean) |

Run `python3 slope_checks.py` for the finite calculations. The script draws its quadratic coefficients from three earlier public programs in the sibling research directories. Run `python3 replay.py /path/to/community-checkout` for the independent Lean replay. An optional second argument supplies the three separately hash-pinned cubic sources offline. [Reproduction driver](replay.py) · [Earlier paired equations](../tame-selector/selector.md)

## Unresolved

The calculations with an occupied position use the raw local equations of a genuine Selmer datum. Simultaneous admissibility of all auxiliary primes, signs, neighbourhoods and slopes in a complete global descent remains a separate requirement.
