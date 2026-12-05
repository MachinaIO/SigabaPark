import Definitions.Def_Foundations_SigncryptionROMPivot

open Foundations SigabaNeo Cslib ROM SigncryptionROMPivot

/-- For the ordinary and sender-corruption ROM signcryption games, the full CCA distinguishing advantage is bounded by the sum of the one-position gaps. The physical adversary clock bounds the number of positions without assumptions on signing, decryption, selection, or hash-query histories. -/
theorem solution (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward : Bool) (A : Machine 6) :
    |outputsOne (ROMSigncryption.ccaExp h p i forward false A) -
      outputsOne (ROMSigncryption.ccaExp h p i forward true A)| ≤
    ∑ j ∈ Finset.range A.time, |outputsOne (play h p i forward (pivot j false) A) -
      outputsOne (play h p i forward (pivot j true) A)| := by
  let rate := fun j : ℕ => outputsOne (play h p i forward (fun k => decide (k<j)) A)
  have start : rate 0 = outputsOne (ROMSigncryption.ccaExp h p i forward false A) := by simp [rate,constant]
  have stop : rate A.time = outputsOne (ROMSigncryption.ccaExp h p i forward true A) := by simp [rate,top]
  rw [← start,← stop]
  have tel : rate 0-rate A.time=∑ j ∈ Finset.range A.time,(rate j-rate (j+1)) := by rw [Finset.sum_range_sub']
  rw [tel]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  simp [rate,switch,show pivot j false = (fun k => decide (k<j)) by funext k; simp [pivot]]
