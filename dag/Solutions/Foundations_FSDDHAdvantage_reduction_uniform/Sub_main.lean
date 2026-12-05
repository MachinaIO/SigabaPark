import Definitions.Def_Foundations_FSDDHAdvantage

open Foundations
open Cslib SigabaNeo DLog FSDDHMachine FSDDHExperiment
open Foundations.FSDDHAdvantage

theorem solution  (P : ZpParams) (z : ℕ) (M D : Machine) (messages : Messages P)
    (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) :
    Crypto.Game.advantage (FSElGamalDDH.real P messages (next P D) false)
      (FSElGamalDDH.real P messages (next P D) true) ≤
    Crypto.Game.advantage (decision P z M D false P.desc.ddhReal) (decision P z M D false P.desc.ddhIdeal) +
    Crypto.Game.advantage (decision P z M D true P.desc.ddhIdeal) (decision P z M D true P.desc.ddhReal) := by
  apply FSDDHAdvantage.bound <;> assumption
