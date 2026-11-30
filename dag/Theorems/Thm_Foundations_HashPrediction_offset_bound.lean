import Definitions.Def_Foundations_HashPrediction

open Foundations Foundations.HashPrediction SigabaNeo

theorem Foundations.HashPrediction.offset_bound (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig)
    (h : UHF.EpsDUF p I) (he : 0 ≤ p.eps) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) :
    prob (masked p I m f) (· = true) ≤ (p.eps : ℝ) := by
  sorry
