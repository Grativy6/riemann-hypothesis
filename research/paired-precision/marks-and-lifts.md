# What changes when we move the mark?

Christopher Daniel Pang and Hearthline · 29 November 2026

Pick either 2,869,771 or 12,622,943. Choose either prime above it in the quadratic field and any place above that in the algebraic closure. At that place, record a class on the chosen tame generator and on its reflected inverse. **The two readings are still coordinates on the full untied module.** If we keep one reading fixed at zero, the other runs freely through one copy of the coefficient ring $A=O/(17^2)$. Moving the mark can change the numbers a class receives. What survives the move is the ability to recover the class from the pair. [Readout theorem and one-sided kernel](AnyMark.lean)

## Why both readings travel

The chosen tame generator detects whether a class vanishes on inertia on its side. The coefficient group is killed by 289 and both supporting primes differ from 17. The linear action is unramified there. Under these conditions, zero on the generator propagates to inertia at every closure place above that base prime. The second reading gives the corresponding statement above the conjugate base prime. In our quadratic field those two base primes exhaust the places over the rational prime. Thus two zero readings at the new mark give two zero readings at our original mark.

We already determined every class at the original mark. Only the zero class gave two zeros there. The new pair is therefore injective. Its source and target are finite and already have equal size by the original coordinate theorem, so it is also surjective. For a reader who keeps only the first reading, prescribe the pairs $(0,a)$ for every $a\in A$. Each pair is realized by exactly one class. Swapping the two readings gives the same conclusion. [Original coordinates](FullReadout.lean) · [Transport and explicit linear equivalence](AnyMark.lean)

A zero-slope tie asks for both tame readings to vanish. At either rational support prime that one tie therefore cuts the entire named module down to zero at every mark. This also holds in a complete admissible tuple when its distinguished prime is over either support and its permitted ramification stays inside our allowance. The distinguished prime supplies the zero slope. The other slopes and Frobenius values do no work at this step. [Tied-module and distinguished-prime results](AnyMark.lean)

Move the probe to a prime whose two base places both lie outside the permitted ramification and both readings become zero for every class. The definition already requires those classes to vanish on inertia there. That probe cannot distinguish the classes that our two support primes can recover. [The four conditions defining membership](https://github.com/leanprover-community/riemann-hypothesis/blob/911eecbf3d94d59345d2fbe809df5cd652c37239/src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean)

## Which character reading can a Frobenius lift change?

Suppose a later prime has a Frobenius lift $f$ and a tame element $t$. Write character values additively. The character attached to an earlier prime vanishes on all inertia at the later one. The later character takes the value one at $t$. Write their two readings of $f$ as $(a,b)$. On $ft^j$ they read $(a,b+j)$. Conversely, any two Frobenius lifts at the same marked place differ by inertia. Every pair with first reading $a$ occurs, and a different first reading is impossible. [Exact set of attainable readings](FrobeniusReadings.lean)

On a dial of size 17, begin with readings $(6,9)$. Eight turns give $(6,0)$. No number of turns gives $(1,0)$. If the first reading had been one, the same eight turns would have given exactly the requested pair.

Each assumption has a small failure case. If the two characters both read one on a single inertia step, starting at $(0,0)$ gives only pairs $(j,j)$, so $(0,1)$ is unreachable. If the step reads $(0,17)$ on dials of size 289, the later reading has only seventeen possible values, all divisible by 17. These are examples on cyclic groups of the two ways the argument can fail.

The maintained two-prime definition requires the earlier character to read **one** on the later Frobenius and the later character to read **zero** there. Fix both local auxiliary records, the first Frobenius in its prescribed set, the required disjointness and norm conditions, and zero slopes at both primes. The full tuple exists by adjusting the later Frobenius **if and only if** its starting reading under the earlier character is already one. A nonzero later slope would require the neighbourhood conditions on the adjusted Frobenius and its reflected inverse as well. [Exact two-prime criterion](FrobeniusReadings.lean) · [Maintained tuple definition](https://github.com/leanprover-community/riemann-hypothesis/blob/911eecbf3d94d59345d2fbe809df5cd652c37239/src/New/Congruences/Selmer/AuxiliaryPrimes.lean)

At our two rational primes the norm condition has an exact ceiling. Subtracting one gives $289\times 9{,}930$ and $289\times 43{,}678$. The two multipliers have remainders 2 and 5 modulo 17. At either base orientation the norm is one modulo $17^N$ precisely when $N\leq 2$. This settles the modulus field of the record at these primes. [Norm calculation](AnyMark.lean)

Chris’s PAL question about a frame carried by an observer prompted the change of mark. PECAN and PEA prompted the check on which reading can actually move when we adjust a lift. The project’s tame-inertia theorem and auxiliary-prime records supply the local mathematics.

## Unresolved

For the two concrete complete records, the earlier character must use the normalization fixed by its chosen tame generator. The [previous cross-prime logarithms](../selmer-length-at-seventeen/frobenius-rows.md) use specified finite-field generators. Determining their scale at the project’s chosen generators remains necessary to decide which of those concrete records pass the cross-prime test. The any-mark result above covers zero slopes. The general pair of nonzero slopes at independently changed marks is a further question.
