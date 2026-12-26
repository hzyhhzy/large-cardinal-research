# Large cardinal research

## At most one Berkeley cardinal in ZF

[Proof](berkeley/Proof.md) · [Finite-fragment proof](berkeley/Finite-fragment.md) · [Lean verification](berkeley/lean/README.md) · [Main theorems](berkeley/lean/Verify.lean)

The argument gives a negative answer for **limit club Berkeley cardinals**. Such a cardinal would itself be Berkeley and have unboundedly many Berkeley cardinals below it. The proof leaves open whether a single Berkeley cardinal or a single club Berkeley cardinal can exist in ZF.

The key step associates a sequence of ultrafilters to an elementary embedding with critical point $h$. Each ultrafilter tests fixed points below $h$. The next ultrafilter in the sequence protects the comparison rank of the preceding one. Together they give a single parameter that rules out the responses required by a Berkeley cardinal at or below $h$.

The [formalization](berkeley/lean/Verify.lean) proves that every model of the first-order axioms of ZF satisfies a closed sentence excluding the two required embedding properties. It suffices to test four formulas on the maps.

This is a research draft, open to independent verification. It uses the definition of limit club Berkeley in [Bagaria, Koellner and Woodin, §3.4](https://par.nsf.gov/servlets/purl/10149501#page=20) and adapts the ultrafilter comparison from [Goldberg, §4](https://arxiv.org/pdf/2106.05916#page=17).
