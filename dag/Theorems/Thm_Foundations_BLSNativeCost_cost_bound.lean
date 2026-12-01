import Definitions.Def_Foundations_BLSNativeCost

open SigabaNeo Foundations ROM Pairing BLSRecognition

theorem Foundations.BLSNativeCost.cost_bound : ∃ K d : ℕ,∀ {I : Type} [Fintype I] [DecidableEq I] (G : Certified.Params)
    (code : I ↪ Word) (R : Message code) (Q t L : ℕ) (A : Machine 2),
    (BLSClosedSingle.machine G code R Q t L A).cost ≤
      K*(BLSNativeCost.size ⟨G,_,R,Q,t,L,A⟩+1)^d := by
  sorry
