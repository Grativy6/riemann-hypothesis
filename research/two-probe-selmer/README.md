# Two coordinates at one marked place

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

At one place over 2,869,771, a local unit reads $x$ and a matched arithmetic Frobenius reads $-((75+15\lambda)x+(68+247\lambda)y)$. The coefficient of $y$ has the explicit inverse $117+134\lambda$ modulo 289. These are evaluations on the actual normalized, untied Selmer module of the level-two cubic example. Every arithmetic Frobenius lift at this place still gives a split two-coordinate readout with the fixed inertia probe. [Pencil proof](one-place.md) · [Try the hidden 17](one-place.html)

| What is established? | Where |
| --- | --- |
| How does the field automorphism act on roots, finite ideles and Artin classes? | [Embedding action](EmbeddingAction.lean) · [Restriction and direction](RootDirection.lean) · [Class-field transport](SymbolTransport.lean) |
| Which scalar transports the real character, and what happens if it is reversed? | [Local reindexing](RotatingIdeles.lean) · [Global equality](CharacterDirection.lean) · [Normalized family and opposite-direction control](AlignedFamily.lean) |
| Which module contains the witnesses? | [Precision $17^2$](Precision.lean) · [The named project datum](NamedSelmer.lean) |
| Which local measurements separate the coordinates? | [Linear section on the first two unit probes](TwoProbeSplit.lean) · [One place, one inertia probe and one Frobenius](OnePlace.lean) · [Change of arithmetic lift](LiftChoice.lean) · [Nonzero 17 on every lift](HiddenSeventeen.lean) · [A tie that changes with the lift](SlopeChange.lean) |

Run `python3 rotation_readings.py` from this directory to reproduce the finite local tables from ordinary integer arithmetic and the preceding principal-element routines. Run `python3 replay.py /path/to/community-checkout` to rebuild the personal prerequisites in an empty object directory and inspect the dependencies of the named results. The optional second argument supplies the three pinned older cubic sources offline. The transport lemma is included in a research namespace so the same chapter can be run against the earlier core and the community submission. [Replay driver](replay.py) · [Prior return criterion](../normalized-character-return/README.md)

## Unresolved

The split quotient supplies a lower bound on the untied module. Determining the remaining kernel and transporting the two-prime auxiliary ties and twists are separate parts of the original example.
