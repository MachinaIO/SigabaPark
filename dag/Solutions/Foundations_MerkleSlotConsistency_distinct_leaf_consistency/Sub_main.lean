import Definitions.Def_Foundations_MerkleSlotConsistency

open Foundations Foundations.MerkleSlotConsistency IndexedSignatureTree MerkleTreePlantedNode MerkleSlotRequests
variable {I W K : Type} [DecidableEq I]

theorem solution (pub : ℕ → K) (serial : K → W) (g d : ℕ) (log : List (List I × W))
    (depth : ∀ e∈log,e.1.length=d)
    (unique : ∀ e∈log,∀ e'∈log,e.1=e'.1 → e.2=e'.2)
    (i : I) (x y : W) (hx : forwarded pub serial g log i x) (hy : forwarded pub serial g log i y) :
    x=y := by
  exact Foundations.MerkleSlotConsistency.compatible pub serial g d log depth unique i x y hx hy
