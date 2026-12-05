import Definitions.Def_Foundations_ThresholdGSResponsePort

open Foundations
open Foundations.ThresholdGSResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L) (i : Fin N)
open Foundations.ThresholdGSResponsePort

theorem solution (w b : ℕ) : (port p L num i w b).M.cost ≤ budget w b m := by
  apply Foundations.ThresholdGSResponsePort.cost (w:=w) (b:=b) <;> assumption
