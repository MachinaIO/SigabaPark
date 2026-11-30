import Definitions.Def_Foundations_Mode_WordSizeP

open SigabaNeo Foundations

theorem solution : ∃ K D : ℕ, ∀ (s k n L : ℕ) (b : Bool),
    CBCR.RB (CBC.params s k n L) b n L ≤
      K * (s+k+n+L+1)^D := by
  obtain ⟨K,D,h⟩ := ModeFactors.Chain.factor
  refine ⟨K*512^D,3*D,?_⟩
  intro s k n L b
  apply (h ⟨CBC.params s k n L, b, n, 0, L⟩).trans
  simpa only [ModeFactors.z,Nat.add_zero] using ModeWord.lift (K := K) (D := D) (ModeWord.chain_loss s k n L)
