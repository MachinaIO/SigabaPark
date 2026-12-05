import Definitions.Def_Foundations_DHROMDecisionCost

open Foundations DHROMDecisionCost
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM ROMKDF CacheEncoding
open DHROMDecisionHash MerkleBounds

/-- Two-sided interactive DH hardness lifts to any three-port machine with a genuine public ROM and both secret-exponent decision tests with zero probability loss and uniform time-plus-description overhead. -/
theorem Foundations.DHROMDecisionCost.twoSidedHardness : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ),I2CDH G sec →
    ∀ A : Machine 3,WinBits sec (K*(h.maxInput+h.outLen+A.cost+1)^d)
      (prob (experiment h G (fun a b j => if j=0 then a else b) A) (fun r => r.1=r.2)) := by sorry
