import Definitions.Def_Foundations_PairingFEAdvantage

open Foundations Foundations.PairingFEAdvantage
open Cslib Pairing PairingFunctionalEvaluation AttributeDBDHKeys
variable (P : Certified.Params)

theorem solution {I : Type} [Fintype I] [DecidableEq I] (S : I → Bool) (A : AttributeDBDHGame.Adversary (I:=I) P) :
    ∃ b : Bool,|((AttributeDBDHReduction.actual P S A false) true).toReal-((AttributeDBDHReduction.actual P S A true) true).toReal|
      ≤2*gap P (AttributeDBDHReduction.reader P S A b) := by
  apply PairingFEAdvantage.attribute_gap_bound <;> assumption
