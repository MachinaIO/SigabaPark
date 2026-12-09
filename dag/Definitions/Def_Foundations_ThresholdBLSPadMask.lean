import Definitions.Def_Foundations_ThresholdBLSGroupTape

/-! A fixed public roster cap extends a variable signer or coalition bitmap with zero bits. -/
namespace Foundations.ThresholdBLSPadMask
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires ShamirRoot
abbrev W := List Bool
def wires (n : ℕ) : List Wire := (List.range n).map Sum.inr
def padded (n : ℕ) (x : W) := List.ofFn fun i : Fin n => x[i.val]?.getD false
noncomputable def machine (n : ℕ) : Stage := ⟨RSAHashWires.machine n (wires n),bound n n,cost _ _ _ (by simp [wires])⟩
theorem run (n : ℕ) (x : W) (h : x.length≤n) :
    (machine n).M.run x=PMF.pure (padded n x) := by
  rw [machine,RSAHashWires.run_machine _ _ _ h]
  congr 1
  apply List.ext_getElem
  · simp [wires,padded]
  · intro j hj hk
    simp [wires,padded,RSAHashWires.read,SigabaNeo.Tape.hd,List.head?_drop]

theorem exact_mask {n m : ℕ} (h : n≤m) (J : Finset (Fin n)) :
    padded m (List.ofFn fun i : Fin n => decide (i∈J))=
      List.ofFn fun i : Fin m => decide (i∈J.map (Fin.castLEEmb h)) := by
  apply congrArg List.ofFn
  funext i
  by_cases hi : i.val<n
  · let j : Fin n := ⟨i.val,hi⟩
    have e : (Fin.castLEEmb h) j=i := Fin.ext rfl
    rw [←e]
    simp
  · have len : n ≤ i.val := by omega
    have no : i∉J.map (Fin.castLEEmb h) := by
      intro hi'
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hi'
      have e : j.val=i.val := congrArg Fin.val eq
      exact hi (e ▸ j.isLt)
    simp [hi,no,List.getElem?_eq_none (by simpa using len : (List.ofFn fun j : Fin n => decide (j∈J)).length≤i.val)]

end Foundations.ThresholdBLSPadMask
