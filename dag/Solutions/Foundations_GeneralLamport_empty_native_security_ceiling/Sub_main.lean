import Definitions.Def_Foundations_GeneralLamportEmptyMachine

open Foundations SigabaNeo

theorem solution :
    ∃ c : ℕ, ∀ (p : Signature.Params) (I : Impl Signature.sig), Signature.IsMsg p [] →
    Signature.Correct p I →
    (∀ k ∈ (Signature.keyGen p I).support, Signature.sign p I k.2 [] = PMF.pure []) →
    Signature.QTimeSecure 1 p I → (2:ℝ)^p.secBits ≤ c := by
  exact ⟨GeneralLamport.EmptyMachine.attacker.cost,GeneralLamport.EmptyMachine.ceiling⟩
