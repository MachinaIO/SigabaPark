import Definitions.Def_Foundations_BLSAggregateCorrect

/-! # Extraction from an aggregate with multiple programmed messages

The selected honest-key entries may all be marked. Each contributes the
same missing challenge product, independently of its message-specific mask.
A foreign key has an embedded challenge only in the proof-of-possession
construction. Its verified possession proof cancels that contribution. -/
namespace Foundations.BLSAggregateExtraction
open BLSArithmetic
variable {q : ℕ} [Fact q.Prime]

structure Row (q : ℕ) where
  honest : Bool
  marked : Bool
  key : ZMod q
  mask : ZMod q
  popMask : ZMod q
  proof : ZMod q

def selected (r : Row q) := r.honest && r.marked
def embedded (pop : Bool) (r : Row q) := (pop || r.honest) && r.marked
def term (b : ZMod q) (pop : Bool) (r : Row q) :=
  r.key * (r.mask + if embedded pop r then b else 0)
def known (pop : Bool) (r : Row q) :=
  r.key*r.mask + if pop && !r.honest && r.marked then r.proof-r.key*r.popMask else 0

/-- Exponent form of the verified possession equation on a foreign key. -/
def Valid (a b : ZMod q) (pop : Bool) (r : Row q) : Prop :=
  (r.honest = true → r.key = a) ∧
    (pop = true → r.honest = false → r.marked = true → r.proof = r.key*(b+r.popMask))

theorem contribution (a b : ZMod q) (pop : Bool) (r : Row q) (h : Valid a b pop r) :
    term b pop r = (if selected r then a*b else 0) + known pop r := by
  rcases r with ⟨i,m,k,x,z,s⟩
  cases i <;> cases m <;> cases pop <;>
    simp_all [Valid,term,embedded,selected,known] <;> ring

theorem split_sum (a b : ZMod q) (pop : Bool) (rs : List (Row q))
    (h : ∀ r ∈ rs, Valid a b pop r) :
    (rs.map (term b pop)).sum =
      ((rs.filter selected).length : ZMod q)*(a*b) + (rs.map (known pop)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hr := contribution a b pop r (h r (by simp))
    have ht := ih (fun x hx => h x (by simp [hx]))
    cases hm : selected r <;>
      simp [hm,hr,ht,List.filter_cons] <;> ring

theorem recover (a b : ZMod q) (pop : Bool) (rs : List (Row q))
    (h : ∀ r ∈ rs, Valid a b pop r) (marked : ∃ r ∈ rs, selected r = true)
    (bounded : rs.length < q) :
    ((rs.map (term b pop)).sum - (rs.map (known pop)).sum) /
      ((rs.filter selected).length : ZMod q) = a*b := by
  have hd : 0 < (rs.filter selected).length := by
    obtain ⟨r,hr,hm⟩ := marked
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hr,hm⟩)
  exact extract _ hd ((List.length_filter_le _ _).trans_lt bounded) _ _ _
    (split_sum a b pop rs h)

end Foundations.BLSAggregateExtraction
