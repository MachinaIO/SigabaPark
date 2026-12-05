import Definitions.Def_Foundations_SigncryptionGateIdentity

open Foundations SigncryptionGateIdentity
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionGateTape
open Foundations.SigncryptionGateIdentity

/-- On reachable states the live admission flag tracks actual identity selection in the genuine ROM game with either setting of forward disclosure. -/
theorem solution {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (L : ℕ) (A : Machine (n+1)) (input : Word) (s : Joint)
    (Good : Joint → Prop) (start : Good s)
    (cap : ∀ q t,Good t → ∀ z∈(ordinary h p i channel cca forward bit q t).support,Good z.2 ∧ z.1.length≤L) :
    (A.runWith (ordinary h p i channel cca forward bit) input s).map (Prod.map id lifted) =
    A.runWith (SigncryptionGateMachine.host (permit channel) (select channel) L
      (ordinary h p i channel cca forward bit)) input (lifted s) := by
  exact SigncryptionGateIdentity.game h p i channel cca forward bit L A input s Good start cap
