import Definitions.Def_Foundations_FSClockedReplay

open Foundations SigabaNeo Cslib
open Foundations.SigmaProtocol Foundations.ROM Foundations.FSSignatureReplay Foundations.FSClockedReplay
open scoped ENNReal

theorem solution {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (cap : ℕ) (A : Machine 2) (ss : SpecialSound R p I) (D : PMF (Sample p)) :
    ((freshGame ps p I y cap A D) true).toReal ≤
      (A.time+1 : ℕ)/(2:ℝ)^p.chalLen + √((A.time+1 : ℕ)*
        ((invert ps p I y (seeds p A (bank p A D)) (fun s => client p cap A (input ps y) s.1) Prod.snd A.time).toOuterMeasure
          {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  exact FSClockedReplay.fresh_inversion ps p I y cap A ss D
