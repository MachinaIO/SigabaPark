import Definitions.Def_Foundations_PasswordChannels
import Definitions.Def_Foundations_NumberKit

open Foundations SigabaNeo

theorem solution
    (F : ℕ) (p : ID.Params) (n k : ℕ) (digest : List Bool → List Bool) (I : Impl ID.sig)
    (laws : PasswordChannels.Laws p n digest I)
    (capture : ∀ A : Machine 3, ∃ B : Machine, B.cost ≤ F * A.cost ∧
      (PasswordChannels.guessLaw p n digest A true).toReal ≤ (PasswordID.inversion n digest).gain B)
    (hard : (PasswordID.inversion n digest).HardAt k)
    (budget : (2 : ℝ)^p.secBits * F ≤ 2^k) :
    ID.Correct p I ∧ ID.Secure p I ID.Attack.direct := by
  refine ⟨PasswordChannels.correct laws, fun A => ?_⟩
  obtain ⟨B,hcost,hgain⟩ := capture A
  apply NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
    (Machine.one_le_cost A) _ hcost (hard B)
  · simpa using budget
  · simpa using (PasswordChannels.secure_law laws A).trans hgain
