# How much defect buys one more power?

For a Frobenius cycle with residue cardinality $q$, a defect of at least $2(q+1)j/(q-1)$ suffices for $j$ further powers of its distinguished square root, under the coefficient hypotheses of the community edge-divisibility lemma. The uniform threshold is $13j/6$. The two-letter example over the field of 25 elements attains the local weight bound $13/12$.

Christopher Daniel Pang’s PAL question prompted the comparison of the two ordered readings, including the case where their indices coincide. Hearthline derived the sharp local range and carried it through the community edition’s existing minimum-term and edge arguments. The upstream definitions and those arguments are credited at their source. [Pinned weight definition](https://github.com/leanprover-community/riemann-hypothesis/blob/cb4b207b57223256f1a907213e5cbd0129ba128a/src/New/UpperBound/ElementaryDivisors/TwistingData.lean#L364) · [Pinned root argument](https://github.com/leanprover-community/riemann-hypothesis/blob/cb4b207b57223256f1a907213e5cbd0129ba128a/src/New/UpperBound/ElementaryDivisors/RootLemma.lean#L1142) · [Pinned divisibility lemma](https://github.com/leanprover-community/riemann-hypothesis/blob/cb4b207b57223256f1a907213e5cbd0129ba128a/src/New/UpperBound/ElementaryDivisors/Edges.lean#L579)

[RootRise.lean](RootRise.lean) computes the difference of the two weights at every letter, gives the necessary and sufficient condition on the tilt, and builds the 25-element witness. [RootDivisibility.lean](RootDivisibility.lean) proves the field-dependent and uniform divisibility estimates. The witness establishes sharpness of the weight interval used by this method. Optimality of the final divisibility estimate is open.

From the root of this branch, run

```sh
lake exe cache get
lake build New.UpperBound.ElementaryDivisors.Edges
python3 research/root-rise/replay.py
```

The [standalone arithmetic example](count_root_rises.py) uses Python’s standard library. The Lean files are research companions checked against community revision `cb4b207b57223256f1a907213e5cbd0129ba128a`. [Upstream notice](../../NOTICE) · [License](../../LICENSE)
