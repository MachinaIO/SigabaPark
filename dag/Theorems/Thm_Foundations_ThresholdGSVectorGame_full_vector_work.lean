import Definitions.Def_Foundations_ThresholdGSVectorGame

open Foundations
open Foundations.ThresholdGSVectorGame
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
open ThresholdGSResponsePort (port input)
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
variable {M C D K : Type} [DecidableEq D]
open Foundations.ThresholdGSVectorGame

theorem Foundations.ThresholdGSVectorGame.full_vector_work (w b : ℕ) :
    (∑ i : Fin N,(port p L num i w b).M.cost) ≤ N*ThresholdGSResponsePort.budget w b m := by
  sorry
