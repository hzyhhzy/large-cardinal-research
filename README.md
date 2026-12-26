# Large cardinal research

## No proto-Berkeley cardinal in ZF

[Read the proof](berkeley/No-Berkeley.md) · [Proof following Lean](berkeley/Single-fragment.md) · [Run the verification](berkeley/lean/README.md) · [Theorems](berkeley/lean/Verify.lean)

The new argument rules out a **single Berkeley cardinal**, and hence a club Berkeley cardinal. It treats the weaker proto-Berkeley hypothesis, which asks only for a critical point below a fixed ordinal in each transitive set containing it. This research draft is open to independent scrutiny.

The key step uses two embeddings that agree on small ordinals but separate a higher ordinal. A countable sequence of ultrafilters then forces an elementary map both to fix and to move the same critical point. The [definition used here](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=12) follows Bagaria, Koellner and Woodin. The comparison builds on [Goldberg's work on choiceless axioms](https://arxiv.org/abs/2106.05916).

## What Lean verifies

```lean
Bk.zf_proves_no_proto  : Bk.ZFProves  Bk.Test.singleSentence
Bk.zf_entails_no_proto : Bk.ZFEntails Bk.Test.singleSentence
```

The [closed sentence](berkeley/lean/Single.lean) excludes even maps passing just four tests in place of full elementarity. The first theorem proves that a finite first-order ZF tableau derivation exists. The second proves the sentence in every model of ZF. [Verify.lean](berkeley/lean/Verify.lean) also states the consequences for proto-Berkeley, Berkeley and club Berkeley cardinals.

## Restricting Power Set to the constructible universe

[Read the paper proof](berkeley/Restricted-Power-Set.md)

Replacing Power Set by Power Set in $L$ preserves **all first-order arithmetic theorems and all provable recursive well-orders of ZF**. Full Separation, Replacement and Strong Collection can be retained.

There is also a conditional model construction. Given a totally Reinhardt $\lambda$ and one elementary embedding $V_{\lambda+1}\to V_{H+1}$ with critical point $\lambda$ and image $H$ of $\lambda$, the weaker base theory has a transitive set model with **exactly one Berkeley cardinal, which is club Berkeley**. Its $V_{\lambda+1}$ exists but has no power set. The consistency of the starting assumptions remains open here. This part has no Lean verification.

## Earlier two-cardinal argument

[At most one Berkeley cardinal](berkeley/Proof.md) · [Finite-fragment proof](berkeley/Finite-fragment.md) · [Lean verification](berkeley/lean/README.md) · [Main theorems](berkeley/lean/Verify.lean)

The earlier argument excludes [limit club Berkeley cardinals](https://par.nsf.gov/servlets/purl/10149501#page=20). It has a separate Lean proof that uses only one upper embedding.
