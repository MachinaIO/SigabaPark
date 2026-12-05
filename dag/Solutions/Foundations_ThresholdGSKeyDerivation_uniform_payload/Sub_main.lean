import Definitions.Def_Foundations_ThresholdGSKeyDerivation

open Foundations
open Foundations.ThresholdGSKeyDerivation
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]
open Foundations.ThresholdGSKeyDerivation

theorem solution (m : Bool) :
    (uniformOfFintype Bool).bind (fun k => ProbComp.eval ((payload G).encrypt k m))=uniformOfFintype Bool := by
  apply Foundations.ThresholdGSKeyDerivation.perfect (m:=m) <;> assumption
