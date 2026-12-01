import Definitions.Def_Foundations_ThresholdBLSExtractPad
import Definitions.Def_Foundations_Impl_PolyUHF

/-! Extending the roster by zero scalar keys and the signer mask by false bits preserves accountability and the hidden correction. -/
namespace Foundations.ThresholdBLSRosterExtend
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open ThresholdBLSPadMask (padded)
variable (P : Certified.Params) {n N : ℕ} (hn : n≤N)
def extend (a : Fin n → F P) (i : Fin N) := if h : i.val<n then a ⟨i.val,h⟩ else 0

theorem agree (a : Fin n → F P) (i : Fin n) : extend P a (Fin.castLE hn i)=a i := by simp [extend]

theorem padding (x : W) (m : ℕ) : padded (x.length+m) x=x++List.replicate m false := by
  apply List.ext_getElem
  · simp [padded]
  · intro i hi hj
    by_cases h : i<x.length
    · simp [padded,List.getElem_append_left h,List.getElem?_eq_getElem h]
    · have l : x.length ≤ i := by omega
      simp [padded,List.getElem_append_right l,List.getElem?_eq_none l]

theorem zeros (w m : ℕ) : (List.replicate m (List.replicate w false)).flatten=List.replicate (m*w) false := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_append_replicate];simp [Nat.add_mul,Nat.add_comm]

include hn in
theorem packed (w : ℕ) (a : Fin n → F P) :
    padded (N*w) (SubsetSumVerifyTape.weights w a)=SubsetSumVerifyTape.weights w (extend P (N:=N) a) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have len : (SubsetSumVerifyTape.weights w a).length=n*w := by simp [SubsetSumVerifyTape.weights,List.length_flatten,Function.comp_def,Nat.mul_comm]
  rw [Nat.add_mul,←len,padding]
  unfold SubsetSumVerifyTape.weights
  conv_rhs => rw [List.ofFn_add,List.flatten_append]
  have lo (i : Fin n) : extend P a (Fin.castLE (Nat.le_add_right n m) i)=a i := agree ..
  have hi (i : Fin m) : extend P a (i.natAdd n)=0 := by simp [extend,Fin.natAdd]
  simp_rw [lo,hi]
  simp [PolyUHF.toBits_zero,zeros]

theorem leaked (v : Fin n) (a : Fin n → F P) :
    extend P (N:=N) (ThresholdBLSFraming.leak P v a)=ThresholdBLSFraming.leak P (Fin.castLE hn v) (extend P a) := by
  funext i
  by_cases h : i.val<n
  · let j : Fin n := ⟨i.val,h⟩
    have e : Fin.castLE hn j=i := Fin.ext rfl
    rw [←e,agree]
    by_cases hj : j=v <;> simp [ThresholdBLSFraming.leak,agree,hj]
  · have ne : i≠Fin.castLE hn v := by rintro rfl;exact h v.isLt
    simp [extend,h,ThresholdBLSFraming.leak,ne]

theorem accepts (a : Fin n → F P) (h : F P) (t : ℕ) (J : Finset (Fin n)) (s : W) :
    ThresholdBLSAccountable.accepts P (fun j => BLSAggregateROM.key P (ThresholdBLSLinear.scalar P (extend P a j))) h t
      (J.map (Fin.castLEEmb hn)) s ↔ ThresholdBLSAccountable.accepts P
        (fun j => BLSAggregateROM.key P (ThresholdBLSLinear.scalar P (a j))) h t J s := by
  rw [ThresholdBLSAccountable.checked,ThresholdBLSAccountable.checked]
  simp [Finset.sum_map,Fin.castLEEmb,extend]

end Foundations.ThresholdBLSRosterExtend
