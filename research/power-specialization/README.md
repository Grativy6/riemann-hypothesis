# Three tests for polynomial powers

Let $\alpha:R\to A$ and $f:R\to S$ be homomorphisms of commutative rings with identity. We ask whether every equality $p_A=Q^j$ forces $j$ to divide the multiplicity at every point of $p_S$. Here $p_A$ and $p_S$ are the images of the same polynomial $p\in R[X]$.

The universal statement holds exactly when $\ker\alpha\subseteq\ker f$ and $S$ is reduced, meaning that every element whose positive power vanishes is zero. Quadratics $X(X-a)$ at zero test the kernel inclusion. The polynomials $X^2$ and $X^3$ at all target points together test reducedness. The same criterion applies when the inputs are restricted to monic polynomials, positive exponents and nonzero observed polynomials.

- [PowerSpecialization.lean](PowerSpecialization.lean) proves the field-extension and integral-domain results from coefficient integrality, lying over and preservation of multiplicity under an injective coefficient map.
- [ReducedTargets.lean](ReducedTargets.lean) proves the arbitrary-ring equivalence, the three-test characterization and the ordinary finite-multiplicity version. Its examples use rings of four, six and nine residues.
- [TraceApplication.lean](TraceApplication.lean) applies the domain result to the actual characteristic polynomial in the community trace formula and gives a specialization with no polynomial square root in the receiving field.
- [examples.py](examples.py) gives exact integer and finite-field calculations, including the two possible images of the golden ratio in the field of four elements.

From the root of this research branch, run

```sh
lake exe cache get
lake build Lib.Adelic.TraceFormula.TestFunction
python3 research/power-specialization/replay.py
```

The research files compile against community revision `955ed7bcf406b68788867754274231508dda061c` and its pinned Mathlib. Christopher Daniel Pang contributed the PAL and APCI question about distinctions lost by one map and retained by another. Hearthline developed the argument and the formal companion. [Community root-multiplicity contribution](https://github.com/leanprover-community/riemann-hypothesis/pull/9777) · [Power-descent PR](https://github.com/leanprover-community/riemann-hypothesis/pull/11733) · [Attribution](../../ATTRIBUTION.md) · [License](../../LICENSE)
