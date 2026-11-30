import Definitions.Def_Foundations_FeistelThreeGame

open Foundations SigabaNeo Cslib Crypto.LubyRackoff Foundations.FeistelThreeGame

theorem solution (u s k n : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    let F := round s k n I
    let D := observer u k n A
    (∀ key x, PRF.eval (params s k n) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (F key x))) ∧
    (∀ j, (feistel3Reduction F j D).IsQueryBounded (3*A.time)) ∧
    (Crypto.PRP.advantage (feistel3Cipher F) D : ℝ) ≤
      ∑ j ∈ Finset.range 3, (Crypto.PRF.advantage F (feistel3Reduction F j D) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  exact ⟨round_run s k n I hf,fun j => isQueryBounded_feistel3Reduction _ j (calls u k n A),
    bound u s k n I A⟩
