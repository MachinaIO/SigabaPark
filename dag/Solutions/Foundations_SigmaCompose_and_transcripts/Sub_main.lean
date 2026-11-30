import Definitions.Def_Foundations_SigmaCompose

open Foundations.SigmaCompose
variable {C X Y T Z X' Y' T' Z' : Type}

/-- Theorem 19.18. Shared-challenge conjunction preserves completeness, special soundness and special HVZK independently. -/
theorem solution (P : Protocol C X Y T Z) (Q : Protocol C X' Y' T' Z') :
    (P.Correct → Q.Correct → (andP P Q).Correct) ∧
    (P.Sound → Q.Sound → (andP P Q).Sound) ∧ (P.HVZK → Q.HVZK → (andP P Q).HVZK) := by
  exact ⟨and_correct P Q,and_sound P Q,and_hvzk P Q⟩
