import Definitions.Def_Foundations_SigncryptionROMPivot

open Foundations SigabaNeo Cslib ROM SigncryptionROMPivot

/-- For the ordinary and sender-corruption ROM signcryption games, the full CCA distinguishing advantage is bounded by the sum of the one-position gaps. The physical adversary clock bounds the number of positions without assumptions on signing, decryption, selection, or hash-query histories. -/
theorem Foundations.SigncryptionROMPivot.onePosition (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward : Bool) (A : Machine 6) :
    |outputsOne (ROMSigncryption.ccaExp h p i forward false A) -
      outputsOne (ROMSigncryption.ccaExp h p i forward true A)| ≤
    ∑ j ∈ Finset.range A.time, |outputsOne (play h p i forward (pivot j false) A) -
      outputsOne (play h p i forward (pivot j true) A)| := by sorry
