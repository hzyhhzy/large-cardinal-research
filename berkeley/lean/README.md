# The Berkeley obstruction in Lean

[Proof using elementary embeddings](../Proof.md) · [Proof following the formalization](../Finite-fragment.md) · [Main declarations](Verify.lean)

The main theorem is

```lean
Bk.zf_entails_obstruction : Bk.ZFEntails Bk.Test.sentence
```

It says that **every model of the first-order axioms of ZF satisfies a particular closed sentence in the language of equality and membership**. The sentence excludes a pair of ordinals $\delta<\theta$ where the lower one has a form of the proto-Berkeley property and the upper one has a form of the Berkeley property. The maps need only pass four tests. Every elementary embedding passes them.

Two consequences in [Verify.lean](Verify.lean) use the full elementarity condition.

| Theorem | Consequence in every model of ZF |
| --- | --- |
| `Bk.ModelsZFAxioms.at_most_one` | Any two Berkeley cardinals are equal. |
| `Bk.ModelsZFAxioms.no_limit_club_berkeley` | There is no club Berkeley cardinal that is a limit of Berkeley cardinals. |

The existence of an individual Berkeley or club Berkeley cardinal remains open in this argument.

## Run the checks

Use Python 3.9 or later and Lean 4.33.1. The [toolchain file](lean-toolchain) selects the version for elan users. Run these commands from the repository root.

```sh
cd berkeley/lean
python check.py --replay
```

The script copies the sources into a new temporary directory, builds their import graph with warnings treated as errors, checks the axiom reports for the three theorems above, and runs `leanchecker --fresh Verify`. This last command uses Lean's kernel to replay the declarations and their imports in a fresh environment. Omit `--replay` for a source build and axiom check alone. Only Lean's own libraries and the Python standard library are needed.

The axiom reports list `propext`, `Classical.choice` and `Quot.sound`. These belong to Lean's metatheory. In particular, Lean can select an object such as a model's unique empty set. The set theory under consideration has no choice axiom, and its sets need not be well-orderable inside the model.

## What exactly is checked?

* [Axioms.lean](Axioms.lean) defines the axioms as formulas. Separation and Replacement range over first-order formulas with parameters. A model consists of an arbitrary carrier with a binary relation satisfying these axioms. No external well-foundedness, standard natural numbers or transitivity of the model is assumed.
* [Sentence.lean](Sentence.lean) defines `Bk.Test.sentence : Formula Empty`. Here `Empty` is the type of free variable names. The theorem `Bk.Test.meaning` identifies its satisfaction condition. Maps are graphs **in the model**. The tests concern equality, membership, having no parent in the domain, and being an unordered pair.
* [Embeddings.lean](Embeddings.lean) defines elementarity by satisfaction of ordinary finite formulas on a set structure. The proof only extracts the four fixed tests. Even in a nonstandard model the internal demand for elementarity entails these tests. [Conclusion.lean](Conclusion.lean) defines the cardinal properties and derives the consequences.
* The main result is a semantic entailment theorem. The Lean argument here does not invoke a completeness theorem or require a coding of satisfaction for arbitrary nonstandard formulas inside the set model.

## Guide to the proof

1. [FirstOrder.lean](FirstOrder.lean) gives judgments for definable terms and predicates. [Compilation.lean](Compilation.lean) translates them to pure formulas. [Models.lean](Models.lean) derives the working set-theory interface from ordinary first-order schemes. This step ensures that a use of Separation cannot silently take an arbitrary external subset.
2. [Recursion.lean](Recursion.lean), [Rank.lean](Rank.lean) and [Omega.lean](Omega.lean) develop recursion and ranks in the model. [Ketonen.lean](Ketonen.lean) gives a well-founded comparison of ultrafilters and shows that fixing the rank of an ultrafilter forces the map to fix the ultrafilter itself.
3. [Control.lean](Control.lean) and [Responses.lean](Responses.lean) encode a finite collection of operations by a single parameter fixed by the map. [Thin.lean](Thin.lean) supplies the required bounds on ranks.
4. [Candidates.lean](Candidates.lean) constructs a table recording least moved ordinals. Each row refers only to earlier rows. [Lower.lean](Lower.lean) obtains a witness from the lower ordinal. [Upper.lean](Upper.lean) constructs a countable sequence of ultrafilters for which such a witness is impossible. [Conclusion.lean](Conclusion.lean) combines these steps.
