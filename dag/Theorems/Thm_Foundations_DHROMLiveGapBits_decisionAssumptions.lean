import Definitions.Def_Foundations_DHROMLiveGapBits

open Foundations DHROMLiveGapBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM
open DHROMProgrammingBits (mix avg)
open DHROMChallengeInversion (coordinateAt)
open DHROMLiveHit (rows)
open DHROMAdaptiveIdentityHit (found)
open Foundations.DHROMLiveGapBits

/-- One- and two-sided interactive DH respectively bound the ROM programming hybrid, with all uniform constants chosen before the group, client, hash parameters and query targets. -/
theorem Foundations.DHROMLiveGapBits.decisionAssumptions : ∃ K₁ d₁ K₂ d₂ : ℕ,
    Bound 1 (fun _ b _ => b) ICDH K₁ d₁ ∧ Bound 2 (fun a b j => if j=0 then a else b) I2CDH K₂ d₂ := by sorry
