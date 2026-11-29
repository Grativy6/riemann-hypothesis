# Which way do the three roots turn?

Christopher Daniel Pang and Hearthline (Codex) · 29 November 2026

Let $F$ be the splitting field of $f(T)=T^3-5T-5$, and number its three roots $r_0,r_1,r_2$. Over $E=\mathbb Q(\sqrt{-7})$ the Galois group rotates them. The earlier five-unit theorem tests a product of local readings on $r_0+1,r_1+1,r_0+3,r_1+3,r_2+3$. It also suggests a shortcut. If the readings at successive roots really transform by the same multiplier, one representative from each of the two triples suffices. Here the multiplier is computed for the original two primes and the original residue logarithms. [Five explicit unit tests](../sextic-ray-descent/five-explicit-units.md)

## Fix the physical coordinates of the calculation

| Rational prime $q$ | Ordered residue roots $R_0,R_1,R_2$ | Generator $g$ | $(q-1)/289$ | $g^{(q-1)/289}\bmod q$ |
| ---: | --- | ---: | ---: | ---: |
| 2,869,771 | 67,903, 387,238, 2,414,630 | 2 | 9,930 | 1,342,354 |
| 12,622,943 | 6,468,336, 7,763,401, 11,014,149 | 5 | 43,678 | 7,739,729 |

The three roots are simple at each prime. The last column has order 289. For a nonzero residue $a$, write $L(a)$ for the unique exponent modulo 289 satisfying

$$
a^{(q-1)/289}=(g^{(q-1)/289})^{L(a)}.
$$

The map is additive on products. For a nonzero $q$-adic number, first divide by $q$ raised to its ordinary valuation. This specifies the reading on the whole local multiplicative group, including its value zero on the rational uniformiser $q$. [Prime data and residue powers](AuxiliaryFrames.lean) · [The local homomorphism](LocalLogs289.lean)

There is a sign check before comparing the two tables. Write $\omega=(1+\sqrt{-7})/2$. Its previously chosen residues are 261,465 and 3,124,421. In the order displayed above, $\Delta=(R_0-R_1)(R_0-R_2)(R_1-R_2)$ is respectively 255,126 and 6,624,624. At **both** primes $\Delta=-5(2\omega-1)\bmod q$. Exchanging two roots at just one prime reverses that identity there. On the ordered global roots, the corresponding alternating product $D$ has $D^2=-175$. Thus $D$ is one of the two elements $\pm5\sqrt{-7}$ in the named sextic field. Once that global sign has been chosen, it is the same choice at both primes. The opposite orbit reverses the residue of $D$ at either prime. This leaves a simultaneous choice of convention and detects a reversal at an individual prime. [Global square root and its twelve readings](QuadraticOrientation.lean) · [Original choices of base prime](../selmer-length-at-seventeen/frobenius-rows.md)

## Attach the readings to the same field

At each prime the three simple roots lift to distinct roots in $\mathbb Z_q$. Since $F$ is the rational splitting field, it embeds in $\mathbb Q_q$. Its rational Galois group is all of $S_3$, so every assignment of the three roots to the three lifts occurs. All assignments start with the same three global roots. [The two splitting fields at the chosen primes](TwoPrimeEmbeddings.lean)

To see that these really are local inputs of the original problem, consider the tuple of completions $F_w$ for $w\mid q$. As an algebra over the rational completion it is the scalar extension of $F$. Evaluating such a tuple at a chosen rational embedding gives a ring homomorphism to $\mathbb Q_q$. On the diagonal copy of $a\in F$ its value is exactly that embedding's value at $a$. The proof uses Tau Ceti's semilocal tensor-product isomorphism and its formula on pure tensors. Taking units gives a homomorphism on the project's actual finite ideles. Retaining just the components above the two original primes leaves each of these readings unchanged. [Local tuples and their diagonal](PlaceBlocks.lean) · [Tau Ceti's semilocal isomorphism](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/RingTheory/DedekindDomain/AdicValuation/Semilocal.lean)

In fact, each embedding reads one actual place. To see why a homomorphism from a finite product of fields to a field selects one factor, look at the coordinate idempotents. They map to zero or one, they sum to one, and two distinct ones multiply to zero. The local map on the selected factor fixes the base completion. It is injective and sends every scalar to itself, so the scalar inclusion is its inverse. Two different embeddings therefore select different places. The six local degrees add to six, and each is positive. This accounts for every place above each prime, with local degree one. [The six places at both primes](SplitPlaces.lean) · [Factorization of an algebra map on a product](https://github.com/TauCetiProject/TauCeti/blob/2a9233e5be32675476ae438bef6f6dd4ba93eb64/TauCeti/Algebra/Algebra/Pi.lean)

## The rotation calculation

Take any commutative ring $A$ receiving $\mathbb Z/289$ and any $\xi\in A$ with $\xi^2+\xi+1=0$. Write $t_+,t_-$ for the two local coefficients at this prime. There are two cyclic orders. At the position indexed by $j$, the positive one sends $r_i$ to the lift of $R_{j+i}$ and the negative one sends it to the lift of $R_{j-i}$, with indices modulo three. Weight their readings by $\xi^j t_+$ and $\xi^{-j}t_-$ respectively.

For either shift $c=1,3$, put $b_j=L(R_j+c)$. The reading on $r_i+c$ is

$$
H_i=\sum_{j=0}^2 \left(\xi^j t_+ b_{j+i} + \xi^{-j}t_- b_{j-i}\right).
$$

Replacing $i$ by $i+1$ reindexes the first sum by $j+1$ and the second by $j-1$. Both pick up **the same multiplier** $\xi^{-1}=\xi^2$. Therefore $H_{i+1}=\xi^2H_i$, including the step returning to the starting root. The two primes have this same law, so their sum has it too. The two polynomial shifts give the actual local evaluations used in this identity. [The signed orbit calculation](WeightedOrbits.lean) · [Evaluating the local product at the global roots](PairCharacters.lean)

For a boundary test, work in $(\mathbb Z/289)[\xi]/(\xi^2+\xi+1)$. Use the first prime, the shift by one and only the negative orbit with coefficient one. The initial row is $219+16\xi$. Its required successor is $86+70\xi$. Sending the negative orbit forward through the indices as well gives $273+203\xi$. All of these values use the same three residue logarithms. Reversing the indexing changes the answer. [Independent integer replay](orbit_checks.py)

## What the second prime must read

For each prime put $Z=t_++t_-$ and $W=\xi t_++\xi^2 t_-$. At $i=0$, the three weights in the sum are $Z,W,-Z-W$. Thus the two numbers that multiply $Z,W$ are $b_0-b_2,b_1-b_2$. Here are all their inputs.

| Prime | Shift | Three residue logs mod 289 | Two coefficients |
| --- | --- | --- | --- |
| First | $+1$ | 237, 18, 34 | 203, 273 |
| First | $+3$ | 264, 231, 83 | 181, 148 |
| Second | $+1$ | 59, 192, 38 | 21, 154 |
| Second | $+3$ | 162, 214, 202 | 249, 12 |

The global character exists precisely when the pair of sums vanishes. The determinant of the second-prime coefficient matrix is 54 modulo 289, a unit. Solving these two equations gives

$$
Z_2=257Z_1+51W_1,\qquad W_2=95Z_1+254W_1.
$$

Modulo 17 this is $Z_2=2Z_1$ and $W_2=10Z_1-W_1$. At a compatible choice there is exactly one continuous character of the named three-root kernel with the specified local restrictions on ideles that are units outside the places over 17. Conversely, a character fitting those restrictions must satisfy both equations. The raw modular equations were available in the earlier chapter. The contribution here is the passage from the actual pair of local homomorphisms, through rotation, to this equivalence on the original kernel. [Character equivalence](CompatiblePair.lean) · [Earlier modular elimination](../selmer-length-at-seventeen/CrossReadings.lean)

The change of coordinates from $t_+,t_-$ to $Z,W$ is reversible over every such $A$. The element $d=\xi^2-\xi$ satisfies $d^2=-3$. Since $96(-3)=1$ modulo 289, $96d$ is an inverse for $d$. These facts also cover coefficient rings with nilpotents.

## Two genuinely free readings

Place the rational generator $g$ at just one selected starting place and one everywhere else. This idele is a unit at every finite place because $q$ does not divide $g$. Its reading isolates the corresponding coefficient $t_+$ or $t_-$. Four such probes recover all four parameters of the two primes from a realizing character. Given *any* $(Z_1,W_1)$, the transfer equations determine $(Z_2,W_2)$. The inverse coordinate change then gives the four local coefficients, and the compatibility criterion yields exactly one character realizing them. Different first-prime pairs give different global characters in this family. [Four individual probes](PrimeProbes.lean) · [Existence, uniqueness and separation](TwoFreeReadings.lean)

## A uniformiser which crosses the boundary

At one selected place, replace a local log by the ordinary valuation modulo 17 and use zero logs everywhere else. Every permitted idele in the ray criterion is a unit at that place. All its readings are zero, and the only global character fitting the restrictions is the trivial one. The selected local uniformiser itself has valuation one, so the prescribed local map reads it as one modulo 17. The trivial global character reads zero there. This is a concrete counterexample to extending the unit-compatibility conclusion to arbitrary local values on uniformisers. It also explains why the principal-element step still does mathematical work. [The boundary on the actual two-prime set](UniformizerBoundary.lean)

## Unresolved

The uniformiser at an auxiliary prime has nonzero valuation, so its image under the resulting global character needs a separate calculation. The root-unit equations determine compatibility on the subgroup in the ray-character theorem. Recovering the local uniformiser readings uses principal elements of norm $\pm q$ and their unit parts one digit deeper. The [earlier arithmetic table](../selmer-length-at-seventeen/frobenius-rows.md) gives concrete candidates for that identification.
