import Axioms
import Sentence

/-!
# The Berkeley obstruction from the first-order axioms of ZF
-/
set_option autoImplicit false
namespace Bk

/-- Truth in all models of the listed first-order axioms, including
externally ill-founded models. -/
def ZFEntails (φ : Formula Empty) : Prop :=
  ∀ (V : Type) [Membership V V], ModelsZFAxioms V →
    φ.holds (Empty.elim : Empty → V)

theorem zf_entails_obstruction : ZFEntails Test.sentence :=
  fun _ _ m => m.modelsZF.obstruction

variable {V : Type} [Membership V V]

theorem ModelsZFAxioms.at_most_one (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ θ : V, BerkeleyCardinal δ → BerkeleyCardinal θ → δ = θ := by
  letI := m.modelsZF.interface
  exact fun _ _ => at_most_one_berkeley_cardinal

theorem ModelsZFAxioms.no_limit_club_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, LimitClubBerkeley δ := m.modelsZF.no_limit

end Bk

#check Bk.zf_entails_obstruction
#print axioms Bk.zf_entails_obstruction
#print axioms Bk.ModelsZFAxioms.at_most_one
#print axioms Bk.ModelsZFAxioms.no_limit_club_berkeley
