import Definitions.Def_Foundations_FDHROMSlot

open Foundations SigabaNeo ROM FDHROMSlot
open scoped ENNReal

/-- For every Q-query ROM signature forger one fixed slot captures at least a 1/(Q+1) fraction of its ordinary forgery probability, counting final verification as the extra slot. This identifies the probability loss before compiling the FDH inverter. -/
theorem Foundations.FDHROMSlot.guessBound (h : ROM.Params) (p : Signature.Params)
    (i : ROMSignature.Implementation) (A : Machine 2) (Q : ℕ)
    (cap : ∀ r ∈ (experiment h p i A).support, r.2.length ≤ Q) :
    ∃ j : Fin (Q+1), prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (Q+1 : ℕ) * prob (experiment h p i A) (fun r => Signature.Wins p r.1 ∧ slot r = j.val) := by sorry
