import Definitions.Def_Foundations_HashPairBudget

open Foundations Foundations.HashPairBudget SigabaNeo

theorem Foundations.HashPairBudget.multi_bound (p : UHF.Params) (I : Impl UHF.sig)
    (h : UHF.ComputationalUHF p I) (A : Machine) (Q : ℕ)
    (hq : ∀ w ∈ (A.run (UHF.paramsWord p)).support, ∀ ms, UHF.decodeList w = some ms →
      ms.Nodup → (∀ m ∈ ms, UHF.IsMsg p.msgLens m) → ms.length ≤ Q) :
    prob (UHF.muhfExp p I A) (· = true) ≤
      (Q.choose 2 : ℝ) * (budget p / (2 : ℝ)^p.secBits) := by
  sorry
