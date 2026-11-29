# What a local Artin symbol remembers

Christopher Daniel Pang and Hearthline (Codex) · 28 November 2026

In the community proof a local Artin symbol already determines the valuation that several Iwahori lemmas asked for a second time. For the full local symbol over a characteristic-zero local field there is a stronger conclusion. Equal symbols have **equal inputs**, down to every unit digit. In the Taylor–Wiles construction this leaves exactly one local choice once the Frobenius class and the tame generator have been specified. [Community PR #10146](https://github.com/leanprover-community/riemann-hypothesis/pull/10146) · [Formal uniqueness of the local choice](LocalChoice.lean)

The same distinction also lets us instantiate an earlier example. Over $\mathbb Q(\sqrt{-7})$, the character of the three roots of $T^3-5T-5$ supplies the project's actual rank-one Selmer datum at level two, with the chosen place above 5, strict condition above 17, and baseline zero. [The named cubic datum](named-cubic.md)

## A finite reading you can do by hand

In $\mathbb Q_{17}$, write a nonzero number as $17^a u$ where $u$ is a 17-adic unit. One unramified character of order $n$ reads $-a\bmod n$ in the project's convention. For $n=3$ the orders 0 and 6 agree. Reading them modulo 5 separates them. Any two different integer orders are separated by some modulus.

The units $1$ and $18$ have the same order and the same residue modulo 17. But
$$ (1+17)^{16}\equiv1+16\cdot17=273\pmod {289}. $$
The unit character $u\mapsto (u^{16}-1)/17\bmod17$ distinguishes them. It is additive on products because $(1+17a)(1+17b)\equiv1+17(a+b)\bmod289$. All 272 unit classes modulo 289 have distinct pairs consisting of their residue modulo 17 and this character value. The integers 1 and 290 still agree on both readings, and differ at the next digit. At any prescribed depth $n\ge1$, $1+17^n$ and 1 agree modulo $17^n$ and differ modulo $17^{n+1}$. [Try the board](local-readings.html) · [All 73,984 products of residue units](unit_dials.py) · [All-depth boundary and finite examples](FiniteDials.lean)

## How the proof earns the sign

Fix a finite place $w$ of a number field $K$, a place $A$ above it, its decomposition group $D_A$, and the local map
$$ \mathrm{Art}_A:K_w^\times\longrightarrow D_A^{\rm ab}. $$
Here abelianization is the topological abelianization. Write $\phi$ for arithmetic Frobenius. The project uses the convention in which a suitable uniformizer $\pi$ maps to the class of $\phi^{-1}$. Its multiplicative valuation satisfies $\log v(\pi)=-1$. For an unramified additive character $\chi:D_A\to\mathbb Q/\mathbb Z$, the symbol of a valuation unit is killed by $\chi$. Multiplying $x$ by $\pi^{\log v(x)}$ produces a valuation unit. It follows directly that
$$ \chi(\mathrm{Art}_A(x))=\log v(x)\,\chi(\phi)=-\operatorname{ord}_w(x)\,\chi(\phi). $$
The same computation works on all elements of the completion. The existing formula for a principal idele follows by restricting the global character to $D_A$. [Project normalization](https://github.com/leanprover-community/riemann-hypothesis/blob/9e0b43a110725ff30f3eeff3be1b0cabab4ea753/src/Lib/ClassField/Local/ArtinMap.lean#L629) · [General local formula and its use in the proof](https://github.com/leanprover-community/riemann-hypothesis/pull/10146/files)

Every value in $\mathbb Q/\mathbb Z$ occurs at $\phi$ for an unramified character. If two symbols agree and their orders differ by a nonzero integer $d$, choose $n>|d|$ and prescribe $\chi(\phi)=1/n$. The difference would read $\pm d/n$, which is nonzero in $\mathbb Q/\mathbb Z$. Hence the orders agree. In particular, if $s^{-1}$ acts by the $q^m$ power map on residues and the class of $s$ is the local symbol of $x$, then $\operatorname{ord}_w(x)=m$. At $m=0$ this gives a unit. At $m=1$ this gives a uniformizer. The comparison in PR #10146 uses this argument in the Iwahori induction, the parahoric and label calculations, and the Taylor–Wiles data. It uses the class-field libraries those callers already import. [Unramified characters with prescribed Frobenius value](https://github.com/leanprover-community/riemann-hypothesis/blob/9e0b43a110725ff30f3eeff3be1b0cabab4ea753/src/Lib/ClassField/Places/LocalFields.lean#L622)

## Why the full local symbol distinguishes every digit

Let $k$ be a characteristic-zero nonarchimedean local field. Suppose the community's local symbol of $x\in k^\times$ is one.

1. **A cyclic extension reads an ordinary field norm.** Let $L/k$ be a finite Galois extension whose Galois group has a faithful character into $\mathbb Q/\mathbb Z$. Embed $L$ into the chosen algebraic closure and restrict the given Galois action to $L$. The kernel of the resulting character fixes exactly $L$. The project's defining cyclic-class identity makes the class $(\chi,x)$ zero. Its cyclic norm theorem then supplies $y\in L^\times$ with $\mathrm N_{L/k}(y)=x$. [Restriction, kernel and norm](CyclicNorm.lean)
2. **Every finite cyclic measurement can be made this way.** Take any homomorphism $f:k^\times\to\mathbb Q/\mathbb Z$ with finite-index kernel. Local existence gives a finite abelian extension $L/k$ with norm group exactly $\ker f$. Its Galois group is isomorphic to $k^\times/\ker f$. The induced character of that quotient is faithful, so step 1 gives $x\in\ker f$. This transfers information between the two implementations through the field norm, an operation both define on $L$. [Local-existence and norm-quotient argument](LocalInjectivity.lean) · [Tau Ceti's local existence theorem](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/NumberTheory/ClassFieldTheory/LocalExistence/Existence.lean#L159)
3. **Finite characters separate local elements.** Fix a uniformizer. The order of $x$ can be read modulo any positive integer. If its order is zero and $x\ne1$, some quotient of the local unit group modulo $\mathfrak p^r$ distinguishes $x$ from one. Characters of a finite abelian group into $\mathbb Q/\mathbb Z$ separate its elements. Therefore an element killed by every finite character must be one. Applied to $x/y$, this proves injectivity. [Separation by finite characters](FiniteCharacters.lean) · [Milne, *Class Field Theory*, v4.03, chapter I, Theorems 1.1 and 1.4](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=29)

Tau Ceti also proves injectivity for its own arithmetic and geometric Artin maps. The argument here starts from the community's stated cyclic-class identity on its chosen decomposition group and applies Tau Ceti to the finite norm extension. It gives injectivity on that particular project's map. In a totally imaginary field the **global** finite-idelic Artin map kills diagonal principal ideles. In our quadratic field the idele of the integer 2 is visibly different from one at a place above 2 and has global symbol one. The domain and the receiving group matter. [Tau Ceti’s own maps](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/NumberTheory/ClassFieldTheory/LocalExistence/ArtinMap.lean#L113) · [Concrete global kernel element](GlobalBoundary.lean)

## Where the local choice was made

The Taylor–Wiles record chooses a uniformizer whose symbol is a specified geometric Frobenius class, a unit whose symbol is the specified tame generator class, and a residue logarithm taking that unit's residue to one. Local reciprocity supplies the first two elements. Injectivity makes each unique. The residue of that tame unit generates the multiplicative group of the residue field, so agreement on the generator forces agreement of the whole logarithm. All records over the same Frobenius datum are equal. Two uniformizers $\pi$ and $-\pi$ have the same valuation and different local symbols. Both give geometric Frobenius classes, so fixing the action on residues alone leaves a genuine choice. [Uniqueness and the opposite case](LocalChoice.lean)

## The class group needed at seventeen

For the cubic root field, Minkowski leaves just the ideal norms 1, 2 and 3. The cubic has no residue root modulo 2 and has the unique root 1 modulo 3. Every ideal of norm 3 consequently contains the principal ideal of the same norm generated by the root plus 2. This proves the cubic class number is one and gives a shorter route on paper to the 17-primary conclusion in the splitting field. [The cubic class group and the three norm relations](class-group.md)

## Replaying the evidence

This research directory uses the earlier sibling `selmer-bounding-ideal`. Its replay also uses three named files from an older research branch. Their public commit and SHA-256 values are in the dependency manifest. If the sibling `cubic-selmer-residue` is present it is used locally. Otherwise the replay fetches just those three files from the pinned public revision. A local directory can also be supplied as the second argument. [Dependency manifest](cubic-dependencies.json) · [Previous research edition](../selmer-bounding-ideal/README.md)

```sh
python3 replay.py /path/to/pinned/community/checkout
python3 unit_dials.py
```

The replay builds the imports and then compiles fourteen new Lean modules and eleven earlier modules into an empty directory. The finite calculation runs with standard Python integer arithmetic. The formalization was tested on the source underlying the preceding research branch and on the community contribution. The project pins Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4` and Tau Ceti `2a9233e5be32`. [Previous source](https://github.com/Grativy6/riemann-hypothesis/tree/da0aa784dc4cb2797e04fd97321f8cf12d7d9f0a) · [Proposed source](https://github.com/Grativy6/riemann-hypothesis/tree/bd14659c2b2da90e840885a9a1e38562897025ed)

Christopher Daniel Pang's PAL, PECAN, PEA, APCI and SEED shaped the inspection question of which choice had actually been earned and which information still had to travel with it. The local reciprocity theorems are classical. The project-specific results here concern the obligations in these named callers and the realization of this cubic example. The detailed global ray-group identification for its two-prime length formula continues to rest on the pencil argument. [Earlier all-precision calculation](../selmer-bounding-ideal/critical-layer.md)
