# Large cardinal research

## A proposed ZF refutation of proto-Berkeley cardinals

[Read the proof](berkeley/No-Berkeley.md) · [The two embeddings](berkeley/No-Berkeley.md#2-two-embeddings-with-a-common-restriction) · [The countable test](berkeley/No-Berkeley.md#4-the-countable-test)

The new argument rules out a **single Berkeley cardinal**, and hence a club Berkeley cardinal. It treats the weaker proto-Berkeley hypothesis, which asks only for a critical point below a fixed ordinal in each transitive set containing it. This research draft is open to independent scrutiny.

The key step uses two embeddings that agree on small ordinals but separate a higher ordinal. A countable sequence of ultrafilters then forces an elementary map both to fix and to move the same critical point. The [definition used here](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=12) follows Bagaria, Koellner and Woodin. The comparison builds on [Goldberg's work on choiceless axioms](https://arxiv.org/abs/2106.05916).

## Earlier result with Lean verification

[At most one Berkeley cardinal](berkeley/Proof.md) · [Finite-fragment proof](berkeley/Finite-fragment.md) · [Lean verification](berkeley/lean/README.md) · [Main theorems](berkeley/lean/Verify.lean)

The earlier argument excludes [limit club Berkeley cardinals](https://par.nsf.gov/servlets/purl/10149501#page=20). Its Lean formalization proves a first-order ZF consequence using four tests on maps. At present this verification covers the earlier two-cardinal obstruction.
