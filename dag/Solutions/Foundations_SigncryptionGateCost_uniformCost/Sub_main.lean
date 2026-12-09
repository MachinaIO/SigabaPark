import Definitions.Def_Foundations_SigncryptionGateCost

open Foundations SigncryptionGateCost
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog MRoutine
open SigncryptionGateTape SigncryptionGatePort SigncryptionGateMachine
open Foundations.SigncryptionGateCost

/-- A fixed polynomial in the client clock and reply width bounds the full admission wrapper overhead, including control states and description length. -/
theorem solution (n : ℕ) (always select : Fin n → Bool) (L : ℕ) (A : Machine n) :
    (SigncryptionGateMachine.machine always select L A).cost≤HashSignS.factK n n (3^21+n+1)*(scale A.time L)^20*A.cost := by
  exact SigncryptionGateCost.gate n always select L A
