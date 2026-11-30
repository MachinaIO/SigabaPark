import Definitions.Def_Foundations_ThresholdFormulaMatrix

/-! Address representation of the recursive formula matrix. Leaf and gate
addresses are paths of zero-based child indices. The exponent follows the
gate address and ranges from one through the gate's local randomness count. -/
namespace Foundations.ThresholdFormulaPath
open ThresholdFormulaMatrix ThresholdFormulaSharing
variable {I : Type} {q : ℕ} [Fact q.Prime]

def leaf : {d : ℕ} → (f : Formula I d) → Leaf f → List ℕ
  | 0,_,_ => []
  | _+1,f,⟨i,t⟩ => i.val :: leaf (f.2.2 i) t

def column : {d : ℕ} → (f : Formula I d) → Col f → List ℕ × ℕ
  | 0,_,z => Empty.elim z
  | _+1,_,.inl z => ([],z.val+1)
  | _+1,f,.inr ⟨i,z⟩ => let c := column (f.2.2 i) z; (i.val :: c.1,c.2)

def read (e : ℕ) : List ℕ → List ℕ → ZMod q
  | [],_ => 0
  | i::_,[] => ((i+1 : ℕ) : ZMod q)^e
  | i::is,j::js => if i=j then read e is js else 0

theorem law : {d : ℕ} → (f : Formula I d) → ∀ (j : Leaf f) (z : Col f),
    read (column f z).2 (leaf f j) (column f z).1=(entry f j z : ZMod q)
  | 0,_,_,z => Empty.elim z
  | _+1,_,⟨_,_⟩,.inl _ => rfl
  | _+1,f,⟨i,j⟩,.inr ⟨t,z⟩ => by
    by_cases h : i=t
    · subst t
      simpa [column,leaf,read,entry] using law (f.2.2 i) j z
    · have hn : i.val≠t.val := fun he => h (Fin.ext he)
      simp [column,leaf,read,hn,entry,Ne.symm h]

theorem length_leaf : {d : ℕ} → (f : Formula I d) → (j : Leaf f) → (leaf f j).length=d
  | 0,_,_ => rfl
  | _+1,f,⟨i,t⟩ => by simp [leaf,length_leaf (f.2.2 i) t]

theorem depth_column : {d : ℕ} → (f : Formula I d) → (z : Col f) → (column f z).1.length<d
  | 0,_,z => Empty.elim z
  | _+1,_,.inl _ => Nat.zero_lt_succ _
  | _+1,f,.inr ⟨i,z⟩ => Nat.succ_lt_succ (depth_column (f.2.2 i) z)

end Foundations.ThresholdFormulaPath
