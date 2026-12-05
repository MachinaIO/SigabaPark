import Definitions.Def_Foundations_HashAuthGame

open Foundations Foundations.HashAuthGame Foundations.HashAuthMachine SigabaNeo

theorem solution (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig)
    (h : UHF.EpsPUF p I) (he : 0 ≤ p.eps) (hm : Nontrivial (HashPrediction.Msg p.msgLens)) :
    MAC.Correct (params bits p) (impl bits p I) ∧
    MAC.cost (impl bits p I) ≤ totalCost
      (limit (MAC.paramsWord (params bits p)) (UHF.boundParamsWord p)
        p.keyLen (p.msgLens.sup id) (I.machine UHF.Alg.hash).time) (UHF.cost I) ∧
    ∀ A : Machine 1, prob (game (params bits p) (impl bits p I) A) (· = true) ≤ (p.eps : ℝ) := by
  exact ⟨correct bits p I,cost_le bits p I,bound bits p I h he hm⟩
