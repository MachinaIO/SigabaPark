import Definitions.Def_Foundations_SigncryptionGateBounds

open Foundations SigncryptionGateBounds
open SigabaNeo Cslib ROM Signcryption ROMHashImpl SigncryptionAdaptiveSelection
open Foundations.SigncryptionGateBounds

/-- The actual chosen-identity ROM game preserves the complete output and final challenger state when the native protected admission wrapper is installed with its uniform reply capacity. -/
theorem solution {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (A : Machine (n+1)) (input : Word) :
    let O := ordinary h p i channel cca forward bit
    (SigncryptionGateMachine.machine (SigncryptionGateIdentity.permit channel) (SigncryptionGateIdentity.select channel)
      (cap h i) A).runWith O input (({} : GameState),empty) = A.runWith O input ({},empty) := by
  exact SigncryptionGateBounds.exactRun h p i channel cca forward bit A input
