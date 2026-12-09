import Definitions.Def_Foundations_DHROMLiveHit

open Foundations DHROMLiveHit
open SigabaNeo Cslib ROM DLog ROMKDF DHSigncryptionROM
open DHROMChallengeInversion (Row)
open DHROMAdaptiveIdentityHit (found foundAt)
open scoped ENNReal
open Foundations.DHROMLiveHit

/-- For an adaptive ROM client with live DH decision access, one native index extractor incurs the client clock factor even when identity fields depend on the whole run. -/
theorem Foundations.DHROMLiveHit.adaptiveQueryLoss {k : ℕ} (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1))
    (slot : ℕ) :
    ∃ j≤A.time,
      prob (rows h G e A) (found G slot) ≤
      A.time * prob (challenge G e (inverter h A j slot)) (fun z => z.1=z.2) := by sorry
