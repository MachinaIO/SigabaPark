import Definitions.Def_Foundations_PKEPublicCPA

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.PublicCPA Foundations.PKE.PublicEmbedding
open scoped ENNReal

theorem Foundations.PKE.PublicCPA.semantic_to_CPA_uniform : ∃ K d : ℕ, ∀ (p : Params) (I : Impl sig) (s : ℕ),
    (∀ B : Machine 1, (2:ℝ)^s * gap p I B ^ 2 ≤ B.cost) →
    (2:ℝ)^p.secBits*((2:ℝ)^p.secBits)^2*budget K d p I (2^p.secBits) ≤ 2^s →
    CPASecure p I := by
  sorry
