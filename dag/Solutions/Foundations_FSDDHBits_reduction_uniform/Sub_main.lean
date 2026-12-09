import Definitions.Def_Foundations_FSDDHBits

open Foundations
open Cslib SigabaNeo DLog FSDDHMachine FSDDHExperiment
open Foundations.FSDDHBits

theorem solution  : ∃ C d : ℕ, ∀ (P : ZpParams) (z k : ℕ) (M D : Machine) (messages : Messages P),
    P.Valid → Ready P M messages → Fits P z messages → DLog.ddh.HardAt P k →
    IndistBits k (4*(C*(P.width+z+M.cost+D.cost+1)^d))
      ((FSElGamalDDH.real P messages (next P D) false) true).toReal
      ((FSElGamalDDH.real P messages (next P D) true) true).toReal := by
  apply FSDDHBits.uniform <;> assumption
