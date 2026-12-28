# Large cardinal research

## There is no Berkeley cardinal in ZF

[Read the proof](berkeley/No-Berkeley.md) · [Proof following Lean](berkeley/Single-fragment.md) · [Run the verification](berkeley/lean/README.md) · [Lean theorems](berkeley/lean/Verify.lean)

**ZF rules out even a single proto-Berkeley cardinal.** This also rules out Berkeley and club Berkeley cardinals. In the [definition of Bagaria, Koellner and Woodin](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=12), every transitive set containing the proposed cardinal as an element must admit an elementary self-embedding with critical point below it.

The proof finds two embeddings that agree on small ordinals and disagree higher up. A countable sequence of ultrafilters then forces an elementary map both to fix and to move its critical point. The comparison builds on [Goldberg’s work on choiceless axioms](https://arxiv.org/abs/2106.05916).

### What Lean verifies

```lean
Bk.zf_proves_no_proto  : Bk.ZFProves  Bk.Test.singleSentence
Bk.zf_entails_no_proto : Bk.ZFEntails Bk.Test.singleSentence
```

The [sentence](berkeley/lean/Single.lean) rules out even maps satisfying just four tests in place of full elementarity. Lean proves that a finite first-order ZF derivation exists and that the sentence holds in every model of ZF. [Verify.lean](berkeley/lean/Verify.lean) gives the consequences for the three cardinal notions.

## Further results and open questions

The following results are paper arguments, open to independent review.

**Weakening Power Set.** Requiring Power Set only in $L$ preserves the first-order arithmetic theorems and the proof-theoretic ordinal of ZF. Whether this theory rules out club Berkeley remains open here. Under additional large-cardinal assumptions, a transitive model has a unique Berkeley cardinal, which is club Berkeley, even with power sets for all ordinals. [Assumptions and proof](berkeley/Restricted-Power-Set.md) · [How much Power Set survives](research-notes/Power-Set.md)

**Rank Berkeley.** If a rank Berkeley cardinal exists, there are arbitrarily large weakly Mahlo cardinals. A related minimization of first disagreements gives a supremum of countable cofinality. The rank Berkeley hypothesis remains open here. [Proof and iterated reflection](research-notes/Rank-Berkeley-Mahlo.md) · [First disagreements of embeddings](research-notes/main/105-exact-od-cut.zh-CN.md)

[Research notes and drafts](research-notes/README.md) · [中文导读](research-notes/README.zh-CN.md) · [Earlier two-cardinal proof](berkeley/Proof.md) · [Earlier finite fragment](berkeley/Finite-fragment.md)

**Reinhardt cardinals.** The author also ran eight AI agents in parallel for about a day to try to prove that the weaker Reinhardt cardinal hypothesis contradicts ZF, but found no contradiction. [Research notes](https://github.com/hzyhhzy/large-cardinal-research-notes)

## License

The code and accompanying documentation are released under the
[MIT License](LICENSE).

If you use these results in academic work, please cite this repository.
