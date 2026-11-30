import Definitions.Def_Foundations_GQChecked

/-! # Uniform cost of rejecting GQ verification

The width covers both public parameters and all four externally supplied
fields. The polynomial includes the malformed-input scan, three Euclidean
algorithms, the challenge comparison, arithmetic verification, and routing. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.GQCheckedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo GQChecked GQTape
open MerkleBounds GQCost RSAHashStages RSAHashWires ShamirRoot
abbrev Index := ℕ × ℕ × ℕ
def w (i : Index) := i.1
def n (i : Index) := i.2.1
def e (i : Index) := i.2.2
abbrev P := Poly w
theorem coord : P w := linear (fun _ => by omega)

theorem checkedCore : P (fun i => (core (w i) (n i) (e i)).bound) := by
  have h := coord
  have uni := GQUnitCheck.bound h
  have vd : P (fun i => (verify (w i) (w i) (w i)).bound) := by
    unfold verify
    apply sqStage (sv _ _ _ ?_ ?_ (power_bound h h)) (sqStage (sv _ _ _ ?_ ?_ (power_bound h h))
      (sqStage (rt _ _ ?_ ?_) (cmp_bound h)))
    all_goals simp only [bytes,width,powArg,pairArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have gate (j : ℕ) (hj : j=0 ∨ j=1 ∨ j=3) (a : Index → Stage) (ha : P (fun i => (a i).bound)) :
      P (fun i => (unitGuard (w i) (n i) j (a i)).bound) := by
    unfold unitGuard
    apply SigmaGate.poly_bound _ _ _ _ _ ?_ ?_ uni ha (MerkleBounds.const _)
    all_goals rcases hj with rfl|rfl|rfl
    all_goals simp only [bytes,width,sizes,unitArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  unfold core
  apply gate 0 (by decide) _ (gate 1 (by decide) _ (gate 3 (by decide) _ ?_))
  apply SigmaGate.poly_bound _ _ _ _ _ ?_ ?_ (GQExtractCost.df true h) (sqStage (rt _ _ ?_ ?_) vd) (MerkleBounds.const _)
  all_goals simp only [bytes,width,sizes,unitArg,challengeArg,verifyArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem uniform : ∃ K d : ℕ, ∀ W n e, (validator W n e).cost ≤ K*(W+1)^d := by
  have hc : P (fun i => (SigmaPacket.machine (pattern (w i)) (packet (w i) 0 0 0 0)).cost) := by
    obtain ⟨C,d,h⟩ := SigmaPacket.uniform
    have len (W : ℕ) : (pattern W).length=4*(2*W+1) := by simp [pattern,LamportCanonU.fields_length]
    have plen (W : ℕ) : (packet W 0 0 0 0).length=4*(2*W+1) := by
      simp [packet,enc_len,bytes];omega
    apply ((MerkleBounds.const C).mul (((((MerkleBounds.const 4).mul (((MerkleBounds.const 2).mul coord).add (MerkleBounds.const 1))).add
      ((MerkleBounds.const 4).mul (((MerkleBounds.const 2).mul coord).add (MerkleBounds.const 1)))).add (MerkleBounds.const 1)).pow d)).of_le
    intro i
    simpa [len,plen] using h (pattern (w i)) (packet (w i) 0 0 0 0)
  have hall := (((MerkleBounds.const 500000).mul hc).mul checkedCore).of_le
    (f:=fun i => (validator (w i) (n i) (e i)).cost) (fun i =>
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (Stage.cost _)))
  obtain ⟨K,d,h⟩ := hall
  exact ⟨K,d,fun W n e => h (W,n,e)⟩

end Foundations.GQCheckedCost
