import Definitions.Def_Foundations_DHROMQueryLoss

open Foundations DHROMQueryLoss
open SigabaNeo Cslib ROM ROMKDF DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal

/-- A fixed public ROM query index captures the DH-coordinate hit event up to the hash client clock factor in the actual receiver-interactive challenge. -/
theorem solution (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (slot : ℕ) (field : ∀ a b,(pre a b).length=slot) :
    ∃ j≤A.time,
      prob (rows h A G) (fun r => coordinateAt G pre post r ∈ r.2.2) ≤
      A.time * prob (challenge G (fun _ b _ => b) (DHROMChallengeInversion.unary h A j slot)) (fun z => z.1=z.2) := by
  exact DHROMQueryLoss.loss h G A pre post slot field
