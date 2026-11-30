import Definitions.Def_Foundations_Mode_WordSizeP

open SigabaNeo Foundations

theorem solution : ∃ K D : ℕ, ∀ (s k n m L : ℕ) (b : Bool),
    CTRR.RB (CTR.params s k m L) b n m L ≤
      K * (s+k+n+m+L+1)^D := by
  obtain ⟨K,D,h⟩ := ModeFactors.Counter.factor
  refine ⟨K*64^D,3*D,?_⟩
  intro s k n m L b
  apply (h ⟨CTR.params s k m L, b, n, m, L⟩).trans
  simpa only [ModeFactors.z,Nat.add_zero] using ModeWord.lift (K := K) (D := D) (ModeWord.loss s k n m L)
