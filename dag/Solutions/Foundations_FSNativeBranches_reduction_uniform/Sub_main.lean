import Definitions.Def_Foundations_FSNativeBranches

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSReplayPass Probability OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal Real
open Foundations.FSNativeBranches

theorem solution {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (cap : ℕ) (A : Machine 2) (ss : SpecialSound R p I) (D : PMF (Sample p)) :
    ((freshGame ps p I y cap A D) true).toReal ≤
      (A.time+1 : ℕ)/(2:ℝ)^p.chalLen+√((A.time+1 : ℕ)*
        ((extractor ps p I y cap A (bank p A D)).toOuterMeasure {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  apply FSNativeBranches.inversion <;> assumption
