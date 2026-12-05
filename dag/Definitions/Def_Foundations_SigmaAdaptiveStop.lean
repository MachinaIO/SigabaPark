import Definitions.Def_Foundations_SigmaAdaptiveSplice
import Definitions.Def_Foundations_SigmaBookCoinMark
import Definitions.Def_Foundations_SigmaBookRecordWord
import Definitions.Def_Foundations_SigmaSessionInitCost

/-! Read the first private transition count at which each nominated verifier query
exists. Compact its saved prefixes into the existing bounded queue. Unreached
positions are excluded even when their nomination bit is set. -/
namespace Foundations.SigmaAdaptiveStop
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaSessionInitTape
def marked {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (k : ℕ) :=
  ((evaluate A x (bits.take k) v).2[j.val]?).isSome
def stop {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) :=
  (List.range (bits.length+1)).find? (marked A x bits v j)
theorem first {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (k : ℕ)
    (hit : stop A x bits v j=some k) :
    k≤bits.length ∧ marked A x bits v j k ∧ ∀ n<k,marked A x bits v j n=false := by
  obtain ⟨ok,i,hi,eq,prior⟩ := List.find?_eq_some_iff_getElem.mp hit
  simp only [List.length_range] at hi
  simp only [List.getElem_range] at eq prior
  subst k
  exact ⟨by omega,ok,fun n hn => by simpa using prior n hn⟩
theorem found {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) :
    (stop A x bits v j).isSome ↔ ((evaluate A x bits v).2[j.val]?).isSome := by
  rw [stop,List.find?_isSome]
  constructor
  · rintro ⟨i,_,yes⟩
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨r,ext⟩ := SigmaBookCoinMark.extendsLog A x (bits.take i) (bits.drop i) v
    rw [List.take_append_drop] at ext
    rw [ext,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ht).1,ht]
    rfl
  · intro yes;exact ⟨bits.length,by simp,by simpa [marked] using yes⟩
def prior {B h : ℕ} (v : Fin B → C h) (j : Fin B) := (full v).take (j.val*h)
def row {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (selected : Bool) : Row :=
  match stop A x bits v j with
  | none => (false,SigmaAdaptiveSplice.job bits.length (B*h) [] [])
  | some k => (selected,SigmaAdaptiveSplice.job bits.length (B*h) (bits.take k) (prior v j))
def rows {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (flags : Fin B → Bool) :=
  List.ofFn fun j => row A x bits v j (flags j)
theorem rowWidth {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (flag : Bool) :
    (row A x bits v j flag).2.length=SigmaAdaptiveSplice.width bits.length (B*h) := by
  unfold row
  split
  · exact SigmaAdaptiveSplice.job_width _ _ _ _ (by simp) (by simp)
  · apply SigmaAdaptiveSplice.job_width
    · simp
    · exact (List.length_take_le ..).trans (Nat.mul_le_mul_right _ j.isLt.le)
theorem handoff {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (flags : Fin B → Bool) (a : ℕ) :
    let rs := rows A x bits v flags
    let w := SigmaAdaptiveSplice.width bits.length (B*h)
    (SigmaSessionInitTape.machine B w a).run (inp rs)=
      PMF.pure (SigmaReplayQueue.pack (SigmaSessionQueue.load B w a (selected rs))) := by
  apply SigmaSessionInitTape.law
  · simp [rows]
  · intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact rowWidth .. 
end Foundations.SigmaAdaptiveStop
