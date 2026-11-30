import Definitions.Def_Foundations_SigmaCompose

open Foundations.SigmaCompose
variable {C X Y T Z X' Y' T' Z' : Type}
variable [AddCommGroup C] [Fintype C] [DecidableEq C]

/-- Theorem 19.19. The two commitment strategies use additive challenge shares and give completeness, special HVZK and a special-sound extractor. -/
theorem solution (P : Protocol C X Y T Z) (Q : Protocol C X' Y' T' Z') (hP : P.HVZK) (hQ : Q.HVZK) :
    (orP P Q).Correct ∧ (orP P Q).HVZK ∧ (P.Sound → Q.Sound → (orP P Q).Sound) := by
  have h := or_hvzk P Q hP hQ
  exact ⟨Protocol.correct_of_hvzk _ h,h,or_sound P Q⟩
