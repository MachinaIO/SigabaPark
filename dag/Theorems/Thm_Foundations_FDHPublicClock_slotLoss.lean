import Definitions.Def_Foundations_FDHPublicClock

open Foundations SigabaNeo ROM FDHROMSlot
open scoped ENNReal

/-- In the ROM signature experiment the best fixed programming slot captures at least a fraction 1/(A.time+1) of all forgeries, including forgeries first hashed during verification. -/
theorem Foundations.FDHPublicClock.slotLoss (h : ROM.Params) (p : Signature.Params)
    (i : ROMSignature.Implementation) (A : Machine 2) :
    ∃ j : Fin (A.time+1), prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ) * prob (experiment h p i A) (fun r => Signature.Wins p r.1 ∧ slot r = j.val) := by sorry
