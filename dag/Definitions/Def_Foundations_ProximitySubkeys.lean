import Definitions.Def_Foundations_ProximityAffineTape

/-! Each field-mask pair used by the vector machine comes entirely from its own
PRF reply, so Alice can compute either round locally from its counter. -/
namespace Foundations.ProximitySubkeys
open SigabaNeo.Lattices.Algo ProximityAffineTape

private theorem unpack_at (P h n : ℕ) (z : List Bool) (j : Fin n) :
    LinearSigma.unpack P h n z j = (val ((z.drop (j.val*h)).take h) : ℕ) := by
  induction n generalizing z with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [LinearSigma.unpack]
    · simp [LinearSigma.unpack, ih, List.drop_drop,Nat.succ_mul,Nat.add_comm]

private theorem portion (h t : ℕ) (x : Fin t → List Bool) (len : ∀ i, (x i).length=2*h)
    (i : Fin t) (v : ℕ) (hv : v≤h) :
    (((List.ofFn x).flatten.drop (i.val*(2*h)+v)).take h) = ((x i).drop v).take h := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.ofFn_succ,List.flatten_cons]
      rw [List.drop_append_of_le_length (by rw [len];omega),List.take_append_of_le_length
        (by simp [len];omega)]
    · simp only [List.ofFn_succ,List.flatten_cons,Fin.val_succ]
      have hs : (j.val+1)*(2*h)+v = (x 0).length + (j.val*(2*h)+v) := by rw [len];ring
      rw [hs, ← List.drop_drop, List.drop_left]
      exact ih (fun j => x j.succ) (fun j => len j.succ) j

theorem independent_labels (P h t : ℕ) (x : Fin t → List Bool) (len : ∀ i, (x i).length=2*h)
    (i : Fin t) :
    let m := LinearSigma.unpack P h (2*t) (List.ofFn x).flatten
    (m (left i),m (right i)) =
      ((val ((x i).take h) : ZMod P), (val ((x i).drop h) : ZMod P)) := by
  have hd : ((x i).drop h).length ≤ h := by simp [len];omega
  dsimp only
  rw [unpack_at,unpack_at]
  simp only [left,right]
  rw [show 2*i.val*h = i.val*(2*h)+0 by ring,
      show (2*i.val+1)*h = i.val*(2*h)+h by ring,
      portion h t x len i 0 (by omega),portion h t x len i h le_rfl,
      List.drop_zero,List.take_of_length_le hd]

end Foundations.ProximitySubkeys
