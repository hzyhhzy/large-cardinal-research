# The Berkeley obstruction in Lean

[Proof using elementary embeddings](../No-Berkeley.md) · [Proof following the formalization](../Single-fragment.md) · [Main declarations](Verify.lean)

```lean
Bk.zf_proves_no_proto  : Bk.ZFProves  Bk.Test.singleSentence
Bk.zf_entails_no_proto : Bk.ZFEntails Bk.Test.singleSentence
```

The first theorem proves **existence of a finite tableau derivation from first-order ZF**. The second proves that the same closed sentence holds in every model of ZF. For each ordinal $\delta$ the sentence gives a transitive set containing $\delta$ in which no self-map can move an ordinal below $\delta$ while passing four fixed formula tests. Every elementary embedding passes them.

These consequences are also checked in [Verify.lean](Verify.lean).

| Theorem | Consequence in every model of ZF |
| --- | --- |
| `Bk.ModelsZFAxioms.no_proto` | No ordinal has the proto-Berkeley property. |
| `Bk.ModelsZFAxioms.no_berkeley` | There is no Berkeley cardinal. |
| `Bk.ModelsZFAxioms.no_club` | There is no club Berkeley cardinal. |

The [earlier argument](../Proof.md) excludes two Berkeley cardinals without using the new two-map construction. Its verification is retained under `Bk.zf_entails_obstruction` and `Bk.zf_proves_obstruction`.

## Run the checks

Use Python 3.9 or later and Lean 4.33.1. The [toolchain file](lean-toolchain) selects the version for elan users. Run these commands from the repository root.

```sh
cd berkeley/lean
python check.py --replay
```

The script copies the sources into a new temporary directory, builds their import graph with warnings treated as errors, checks the axiom reports for the listed theorems, and runs `leanchecker --fresh Verify`. This last command uses Lean's kernel to replay the declarations and their imports in a fresh environment. Omit `--replay` for a source build and axiom check alone. Only Lean's own libraries and the Python standard library are needed.

The axiom reports list `propext`, `Classical.choice` and `Quot.sound`. These belong to Lean's metatheory. In particular, Lean can select an object such as a model's unique empty set. The set theory under consideration has no choice axiom, and its sets need not be well-orderable inside the model.

## What exactly is checked?

* [Axioms.lean](Axioms.lean) defines the axioms as formulas. Separation and Replacement range over first-order formulas with parameters. A model consists of an arbitrary carrier with a binary relation satisfying these axioms. No external well-foundedness, standard natural numbers or transitivity of the model is assumed.
* [Single.lean](Single.lean) defines `Bk.Test.singleSentence : Formula Empty` using the formulas from [Sentence.lean](Sentence.lean). Here `Empty` is the type of free variable names. The theorem `Bk.Test.single_meaning` identifies its satisfaction condition. Maps are graphs **in the model**. The four tests concern equality, membership, belonging to no member of the domain, and being an unordered pair.
* [Embeddings.lean](Embeddings.lean) defines elementarity by preservation of ordinary finite formulas on a set structure. [Fragment.lean](Fragment.lean) proves that this implies the four tests. Each test is also a fixed standard instance of any internal requirement of full elementarity, even in a nonstandard model. [Conclusion.lean](Conclusion.lean) defines the cardinal properties.
* [FiniteNames.lean](FiniteNames.lean) independently reduces the axioms and elementarity to formulas with finitely many variable names. It also checks the four tests by explicitly relativizing their quantifiers to the domain of the proposed embedding.
* [Tableau.lean](Tableau.lean) defines finite derivations inductively. Its eight rules include adding any instance of a first-order ZF axiom. All rule premises refer only to finite syntax. [Agenda.lean](Agenda.lean), [Saturation.lean](Saturation.lean) and [Countermodel.lean](Countermodel.lean) build a model from a branch with no finite derivation. [Derivation.lean](Derivation.lean) proves soundness and completeness. The result is an existence proof of a finite derivation. The repository does not contain an unrolled tableau tree.

## Guide to the proof

1. [FirstOrder.lean](FirstOrder.lean) gives judgments for definable terms and predicates. [Compilation.lean](Compilation.lean) translates them to pure formulas. [Models.lean](Models.lean) derives the working set-theory interface from ordinary first-order schemes. This step ensures that a use of Separation cannot silently take an arbitrary external subset.
2. [Recursion.lean](Recursion.lean), [Rank.lean](Rank.lean) and [Omega.lean](Omega.lean) develop recursion and ranks in the model. [Ketonen.lean](Ketonen.lean) gives a well-founded comparison of ultrafilters and shows that fixing the rank of an ultrafilter forces the map to fix the ultrafilter itself.
3. [Control.lean](Control.lean) and [Responses.lean](Responses.lean) encode a finite collection of operations by a single parameter fixed by the map. [Thin.lean](Thin.lean) supplies the required bounds on ranks.
4. [LocalRows.lean](LocalRows.lean) constructs a table of least moved ordinals. Each row has its own bounded domain and refers only to earlier rows. The value is independent of the length of the table.
5. [ThinHeights.lean](ThinHeights.lean) gives unboundedly many heights suitable for the rank comparison. [Escape.lean](Escape.lean) and [Landings.lean](Landings.lean) produce two maps that transport the tests and agree on small ordinals but give different images of a higher ordinal.
6. [TwoMaps.lean](TwoMaps.lean) uses the two maps to form a single countable list of ultrafilters. The least move of a map passing that list yields the contradiction. The [companion note](../Single-fragment.md) explains the details.
