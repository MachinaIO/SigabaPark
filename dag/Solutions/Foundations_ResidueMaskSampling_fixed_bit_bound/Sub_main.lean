import Definitions.Def_Foundations_ResidueMaskSampling

open Foundations
open SigabaNeo Cslib NumberKit HashPrediction
open scoped ENNReal
open Foundations.ResidueMaskSampling

theorem solution (p : UHF.DUFParams) [NeZero p.modulus] (t : ℕ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF p I) (he : 0 ≤ p.eps) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) :
    prob (game p t I m f) (·=true) ≤ (1 + (p.modulus : ℝ)/2^t) * (p.eps : ℝ) := by
  exact Foundations.ResidueMaskSampling.success p t I h he m f
