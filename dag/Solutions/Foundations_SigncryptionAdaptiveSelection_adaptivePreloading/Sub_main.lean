import Definitions.Def_Foundations_SigncryptionAdaptiveSelection

open Foundations SigncryptionAdaptiveSelection
open SigabaNeo Cslib ROM Signcryption

/-- Independent key generation commutes with adaptive identity selection in the ROM while preserving prior adversarial hash queries and the complete joint state. -/
theorem solution {n : ℕ} {α : Type} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (kg : PMF Key) (law : ∀ s,ROMSigncryption.gen h p i s=kg.map (fun x => (x,s)))
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (C : Client n α) (s : Joint) :
    let O := ordinary h p i channel cca forward bit
    (pairs kg).bind (fun keys => preload O p channel forward keys C s)=ProbOracleComp.runWith O C s := by
  exact SigncryptionAdaptiveSelection.exchange h p i kg law channel cca forward bit C s
