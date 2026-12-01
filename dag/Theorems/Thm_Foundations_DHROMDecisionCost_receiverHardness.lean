import Definitions.Def_Foundations_DHROMDecisionCost

open Foundations DHROMDecisionCost
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM ROMKDF CacheEncoding
open DHROMDecisionHash MerkleBounds

/-- Receiver-interactive DH hardness lifts to any two-port machine with a genuine public ROM and the receiver decision test with zero probability loss and uniform time-plus-description overhead. -/
theorem Foundations.DHROMDecisionCost.receiverHardness : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ),ICDH G sec →
    ∀ A : Machine 2,WinBits sec (K*(h.maxInput+h.outLen+A.cost+1)^d)
      (prob (experiment h G (fun _ b _ => b) A) (fun r => r.1=r.2)) := by sorry
