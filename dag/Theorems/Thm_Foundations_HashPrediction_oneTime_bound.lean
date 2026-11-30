import Definitions.Def_Foundations_HashPrediction

open Foundations Foundations.HashPrediction SigabaNeo

theorem Foundations.HashPrediction.oneTime_bound (p : UHF.BoundParams) (I : Impl UHF.sig)
    (h : UHF.EpsPUF p I) (he : 0 ≤ p.eps) (hm : Nontrivial (Msg p.msgLens))
    (A : PMF (Strategy p)) :
    prob (A.bind (forge p I)) (· = true) ≤ (p.eps : ℝ) := by
  sorry
