# One place reads two coordinates

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

At one specified place over the rational prime **2,869,771**, two measurements suffice to recover two full coordinates modulo $17^2$. The first uses the local unit 2. The second uses an arithmetic Frobenius at that very place. Give the hidden coordinate the value 17 and the first coordinate the value zero. In the coefficient convention below, Frobenius reads $136\lambda$. Reducing modulo 17 erases that answer; keeping it modulo 289 recovers 17. [Play the measurement](one-place.html) · [Exact reading](OnePlace.lean)

## The objects on the bench

Let $E=\mathbb Q(\sqrt{-7})$ and let $F$ be the splitting field of $X^3-5X-5$. The extension $F/E$ is cyclic of order three. Let $\theta$ denote the project's named cubic character on $G_E$, with kernel $H=G_F$. Our local units live at the twelve places of $F$ above the two auxiliary primes 2,869,771 and 12,622,943. The place used for the two measurements is the first positive place at the first prime in the earlier global labelling. Its first labelled root reduces to 67,903. [Field and root labelling](../sextic-ray-descent/SexticField.lean) · [Named local places](../two-prime-ray-characters/PrimeProbes.lean)

Write $\lambda^2+\lambda+1=0$ in a commutative ring $A$ receiving $\mathbb Z/289$. At the first prime write $x,y$ for the positive and negative unit parameters, measured at index zero. The earlier two-prime calculation uses coordinates $Z=x+y$ and $W=\lambda x+\lambda^2y$. Its ray criterion specifies all four parameters and the unique global character $\mu$ on $H$ for each $Z,W$. [Two free readings](../two-prime-ray-characters/TwoFreeReadings.lean)

## Which way does the weight turn?

There are three labelled roots, with indices modulo three. The two orbits of embeddings read global root $i$ at index $j+i$ or $j-i$. A quadratic-base element $g$ permutes the roots by a shift $d$. To find $d$, look at the image of root zero. Every permutation coming from $F/E$ has cube one. Of the six permutations of three objects, the identity and the two cyclic shifts are precisely those with this property. Thus this one image determines the entire permutation. [Restriction of the actual Galois action](RootDirection.lean)

Moving a finite idele by $g$ precomposes its embedding by $g|_F$. For a field element this follows by evaluating the three roots. For a general finite adele the two maps are continuous and the field is dense in its finite adeles. Consequently the positive local logarithm at slot $j$ after the move is the old one at $j+d$. The negative local logarithm is the old one at $j-d$. [Embedding and density argument](EmbeddingAction.lean)

Here is the sign calculation. Write the positive contribution as $\sum_j\lambda^j a_j$. After the move it reads $\sum_j\lambda^j a_{j+d}$. Name the old slot $i=j+d$ and its new weight becomes $\lambda^{i-d}$. The whole sum acquires the factor $\lambda^{-d}$. In the negative orbit the weights and shift both reverse, giving **the same factor**. One nonzero entry in a three-cell row demonstrates the direction. [All local inputs](RotatingIdeles.lean)

Class-field reciprocity transports the Artin symbol of the moved idele to the conjugate class. The move also preserves the group of ideles on which the ray character is specified. The two homomorphisms $h\mapsto\mu(ghg^{-1})$ and $h\mapsto\lambda^{-d}\mu(h)$ therefore agree on the specified local readings. Uniqueness on the sextic kernel promotes this to equality for every $h\in H$. This is where the argument passes from a permutation diagram to the actual Galois character. [Transport under a field isomorphism](SymbolTransport.lean) · [Global conjugation equation](CharacterDirection.lean)

For the chosen normalizer $\gamma$, let $T$ be the image in $A$ of the source cube root. If $d=1$, take $\lambda=T^2$. If $d=2$, take $\lambda=T$. Both choices give $\lambda^{-d}=T$. With only the weight reversed, the discrepancy is $T^2-T$. Its square is $-3$, a unit modulo 289, so a character that survived both choices would vanish on the entire kernel. This conclusion also holds with nilpotent coefficients. [Alignment and opposite-direction control](AlignedFamily.lean)

## Getting into the specified Selmer module

For a normalized cocycle $z$ over $E$, its restriction to $H$ is $\mu$ and $z(\gamma)=0$. The commutator $g\gamma g^{-1}\gamma^{-1}$ lies in $H$. Evaluating the two products $(g\gamma g^{-1}\gamma^{-1})\gamma g=g\gamma$ forces the unique candidate
$$
z(g)=(1-T)^{-1}\mu(g\gamma g^{-1}\gamma^{-1}).
$$
The conjugation equation just established makes this candidate satisfy the cocycle law. Its local constancy follows from its formula. [Normalized return](../normalized-character-return/README.md)

Take the original named level-two datum over its coefficient ring $O$ and put $A=O/(17^2)$. The datum has both an ambient parameter $\gamma_0$ and an internal normalizing element `T.γ` used in its relations. We use the internal element. Its recorded scalar and the faithful cubic kernel show that it takes the required character value. The strict condition at 17 annihilates the full local decomposition groups; the new cocycles are unramified away from 5 and the two auxiliary rational primes. The remaining normalizing relation is exactly $z(\gamma)=0$. These facts give membership in the maintained `selmerModule` with the datum's own representation and `T.classRelations`, allowing ramification at the two auxiliary primes. For each $Z,W$ this ray family gives a unique normalized cocycle in that module, and its unit readings distinguish the coordinates. [Actual datum and membership](NamedSelmer.lean) · [Local conditions](../normalized-character-return/StrictSeventeen.lean)

The distinction between 17 and zero is genuine in this coefficient module. If $17=17^2u$ in $O$, cancellation in the field would give $1=17u$. Every $u\in O$ has 17-adic norm at most one, whereas $|17|_{17}<1$. [Coefficient precision](Precision.lean)

## The pencil calculation at one place

At this place the positive-order uniformiser reads
$$
 (282+90\lambda)Z+(132+207\lambda)W.
$$
Substitute $Z=x+y$, $W=\lambda x+\lambda^2 y$ and reduce with $\lambda^2=-1-\lambda$. For the coefficient of $x$ this gives $282+222\lambda+207\lambda^2=75+15\lambda$. For $y$ it gives $282+90\lambda+132\lambda^2+207\lambda^3=357-42\lambda=68+247\lambda$ modulo 289. The positive-order uniformiser has the inverse arithmetic Frobenius class. Choose a representative $p$ in inertia for the unit 2 and an arithmetic Frobenius $f$ matched to that uniformiser. Their readings are
$$
 z(p)=x,\qquad z(f)=-\big((75+15\lambda)x+(68+247\lambda)y\big).
$$
[Preceding individual table](../individual-uniformisers/NumericIndividual.lean) · [Local representatives and sign](OnePlace.lean)

The norm of $a+b\lambda$ is $a^2-ab+b^2$. With $a=68$, $b=247$ this is 285 modulo 289, or $-4$. Its inverse is 72. Multiplying the conjugate by 72 gives $(68+247\lambda)^{-1}=117+134\lambda$. Hence the reconstruction is
$$
 y=(117+134\lambda)\big(-z(f)-(75+15\lambda)z(p)\big).
$$
At $x=0,y=1$, the two readings are $0$ and $221+42\lambda$. At $x=0,y=17$ they are $0$ and $136\lambda$. Multiplication by the inverse in the second example returns $(0,136)\mapsto(17,0)$ in the calculation ring $(\mathbb Z/289)[\lambda]/(\lambda^2+\lambda+1)$, with the minus sign shown above. The displayed coefficient pairs are coordinates in that ring. The formulas also hold after mapping into the project coefficient ring $O/(17^2)$. There, $(-36\lambda^2)(136\lambda)=17$ and $17\ne0$, so the reading really is nonzero. [Actual nonzero witness](HiddenSeventeen.lean). [Independent integer and residue-log calculation](rotation_readings.py)

## What changes with the Frobenius lift?

A different arithmetic Frobenius at the same place differs from the matched one by an inertia element. A local unit representing that difference contributes its residue logarithm times $x$. In particular an input with $x=0$ has the same response on every arithmetic lift. Conversely, multiplying $f$ by $p^n$ gives an actual Frobenius whose reading increases by $n x$. The field fixes the coefficient of $y$ through this change. [Change of lift and realized offsets](LiftChoice.lean)

For the whole untied module, the two local evaluations have an $O$-linear right inverse at **every** arithmetic Frobenius at this place. To see it, pick one class with unit reading 1. Pick another with unit reading 0 and Frobenius reading 1 using the inverse just computed. The second class keeps that Frobenius reading on every lift. For any requested pair, first use the first class to set the unit reading, then use the second to correct the Frobenius reading. Coefficients in $A$ multiply these classes because every such coefficient lifts to $O$. This gives a direct summand carrying two complete $O/(17^2)$ coordinates. The exact formula above uses the matched lift. [Linear section](TwoProbeSplit.lean) · [Arbitrary arithmetic lifts](LiftChoice.lean)

## A finite-slope equation can change its answer

Take the same inertia element $p$ and matched Frobenius $f$. Prescribe $z(p)=1$ and $z(f)=0$. The inverse gives the concrete hidden input $y=171+31\lambda$ when $x=1$. Now choose $f'=pf$. Multiplying by an inertia element preserves the Frobenius property, and the cocycle law gives $z(f')=1$. Thus **the same normalized class** satisfies the slope-one equation $z(p)=z(f')$. With the earlier lift, $z(p)=s z(f)$ would say $1=s\cdot0$ for every proposed finite slope $s$. This is an explicit boundary on changing representatives while describing a constraint by a single finite slope. The community definition specifies both its local data and the second conjugate equation; locating those particular choices is a further obligation. [Witness inside the named module](SlopeChange.lean)

## Provenance and unresolved work

Chris Pang asked to run every directional idea both ways and to identify what survives at the next step. The PAL ledger tracked the local readings, the global action, the normalization and the actual datum as separate claims. The two-prime calculation and individual principal-element rows come from the earlier Pang–Hearthline chapters. The community development supplies the arithmetic and Selmer definitions, and the proof uses its reciprocity law. Our shared field-isomorphism step also simplifies two callers in the maintained project. [Community contribution](https://github.com/leanprover-community/riemann-hypothesis/pull/11007) · [Research archive and corpus](https://github.com/Grativy6/rh_proof_redteam)

The kernel of the two local evaluations on the whole module remains to be determined. The datum's auxiliary ties impose additional equations, and twisting changes the coefficient action. A single tie of the form $z(p)=s\,z(f)$ restricts this summand to the reading pairs $(s v,v)$. Identifying the simultaneous ties with the project's specific choices of generators and Frobenius is the next comparison.
