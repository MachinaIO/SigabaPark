import Definitions.Def_Foundations_SealedTagWideSecurity

/-! Canonical pad requests give the typed counter-mode PRF even with the real challenger's input-length guard. -/
namespace Foundations.SealedTagWideCanonical
open SigabaNeo Cslib
open SealedTagWidePort (expanded packed slots counters)
theorem pad (v d L m : ℕ) (hl : L≤2^d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    expanded v d L m hl (SealedTagWideSecurity.guarded f) (PRF.funWord iv)=PRF.funWord (SealedTagCounterRows.wide v d L m hl f iv) := by
  let raw := fun w => PRF.funWord (f (PRF.wordFun (v+d) w))
  rw [← SealedTagWidePort.allWidths v d L m hl iv f]
  by_cases pos : 0<v+d
  · let xs := List.ofFn fun i : Fin L => PRF.funWord (SealedTagCounterRows.address v d L hl (iv,i))
    have rep : packed v (slots v d L hl) (PRF.funWord iv)=xs.flatten := by
      rw [packed,slots,if_neg (Nat.ne_of_gt pos),List.take_of_length_le (PRF.funWord_length iv).le]
      simp only [counters,xs,List.flatMap_def,List.map_ofFn,Function.comp_apply]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      exact (List.ofFn_fin_append iv ((BitString.equivFin d).symm (Fin.castLE hl i))).symm
    have size : ∀ w∈xs,w.length=v+d := by simp [xs,PRF.funWord_length]
    have len : xs.length≤L := by simp [xs]
    simp only [expanded,rep,ParallelInnerRuntime.packets (v+d) m L pos _ xs len size]
    apply List.flatMap_congr
    intro w hw
    simp [SealedTagWideSecurity.guarded,size w hw]
  · obtain rfl : v=0 := by omega
    obtain rfl : d=0 := by omega
    have lim : L≤1 := by simpa using hl
    interval_cases L <;> simp [expanded,packed,slots,ParallelRuntimeVector.bytes,SealedTagWideSecurity.guarded]
end Foundations.SealedTagWideCanonical
