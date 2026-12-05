import Definitions.Def_Foundations_OAEPPairSelection

namespace Foundations.OAEPPairSelection
open SigabaNeo Cslib Cslib.Probability ROM
open scoped ENNReal


theorem two_slot_cost : ∃ K d : ℕ,∀ (g : Bool) (B : Machine) (i j : ℕ),
    (solver g B i j).cost≤K*(1+B.cost+i+j)^d := by
  sorry

end Foundations.OAEPPairSelection
