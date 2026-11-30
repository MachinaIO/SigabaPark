import Definitions.Def_Foundations_ROMKDFSingle

open Foundations SigabaNeo ROMHashImpl ROMKDF

theorem Foundations.ROMKDF.queryGuessBound_uniform (h : ROM.Params) (d : Source) (hd : ValidSource h d) (A : Machine 1) (Q : ℕ) (cap : Budget h A Q) :
    cost (kdf h) = kdfCap h + 2*h.outLen + 1298 ∧
    (∀ leak l, l ∈ (simulatedList h A leak).support → l.length ≤ Q) ∧
    |outputsOne (experiment h (kdf h) d true A) - outputsOne (experiment h (kdf h) d false A)| ≤
      listSuccess h A d ∧
    ∃ j ≤ Q, |outputsOne (experiment h (kdf h) d true A) - outputsOne (experiment h (kdf h) d false A)| ≤
      Q * singleSuccess h d A j := by sorry
