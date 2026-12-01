import Definitions.Def_Foundations_FSRecordBudget

open Foundations
open SigabaNeo DLog SigmaProtocol FSRecordUnmask GQTape ShamirRoot RSAHashWires RSAHashStages
open SigabaNeo.Lattices.Algo MerkleBounds SchnorrM.SchnorrImpl
open Foundations.FSRecordBudget

theorem solution  : ∃ C d : ℕ,∀ (P : ZpParams) (p : SigmaProtocol.Params) (coins B : ℕ), P.Valid →
    (FSRecordUnmask.machine P p coins B).cost≤C*(P.width+coins+p.secBits+p.chalLen+B+1)^d := by
  apply FSRecordBudget.uniform <;> assumption
