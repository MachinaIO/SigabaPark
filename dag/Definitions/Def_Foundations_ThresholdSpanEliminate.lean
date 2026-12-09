import Definitions.Def_Foundations_ThresholdSpanTape

/-! Finite-field row elimination for the reconstruction and extension systems.
Each recursive call removes one equation. Eliminating its pivot from all
remaining equations leaves that coordinate free for back substitution. -/
namespace Foundations.ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
abbrev Row (F : Type) (n : ℕ) := (Fin n → F) × F
def dot (a x : Fin n → F) := ∑ j,a j*x j
def holds (r : Row F n) (x : Fin n → F) := dot r.1 x=r.2

def materialize (f : Fin n → F) : Fin n → F :=
  let a := Vector.ofFn f
  fun j => a[j]

@[simp] theorem materialize_apply (f : Fin n → F) (i : Fin n) : materialize f i=f i := by simp [materialize]

def reduce (r : Row F n) (j : Fin n) (s : Row F n) : Row F n :=
  let a := s.1 j/r.1 j
  (materialize (fun l => s.1 l-a*r.1 l),s.2-a*r.2)

def put (x : Fin n → F) (j : Fin n) (a : F) := materialize (fun l => x l+if j=l then a else 0)

theorem eval_reduce (r s : Row F n) (j : Fin n) (x : Fin n → F) :
    dot (reduce r j s).1 x=dot s.1 x-(s.1 j/r.1 j)*dot r.1 x := by
  simp [reduce,dot,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem eval_put (r x : Fin n → F) (j : Fin n) (a : F) :
    dot r (put x j a)=dot r x+r j*a := by
  simp [dot,put,mul_add,Finset.sum_add_distrib,mul_ite]

def pivot (r : Row F n) := (List.finRange n).find? (fun j => decide (r.1 j≠0))

def solve : List (Row F n) → Option (Fin n → F)
  | [] => some (fun _ => 0)
  | r::rs =>
    match pivot r with
    | none => if r.2=0 then solve rs else none
    | some j => (solve (rs.map (reduce r j))).map fun x =>
        put x j ((r.2-dot r.1 x)/r.1 j)
termination_by rs => rs.length
decreasing_by all_goals simp_wf; all_goals omega

theorem solve_witness (rs : List (Row F n)) (w : Fin n → F) (hw : ∀ r∈rs,holds r w) :
    ∃ x,solve rs=some x ∧ ∀ r∈rs,holds r x := by
  cases rs with
  | nil => exact ⟨_,by rw [solve],by simp⟩
  | cons r rs =>
    have hr := hw r (by simp)
    have ht : ∀ s∈rs,holds s w := fun s hs => hw s (by simp [hs])
    cases hj : pivot r with
    | none =>
      have hz : ∀ j,r.1 j=0 := by
        intro j
        have h := List.find?_eq_none.mp hj j (List.mem_finRange j)
        simpa using h
      have hr0 : r.2=0 := by simpa [holds,dot,hz] using hr.symm
      obtain ⟨x,hx,hxs⟩ := solve_witness rs w ht
      exact ⟨x,by rw [solve,hj,if_pos hr0,hx],by simpa [holds,dot,hz,hr0] using hxs⟩
    | some j =>
      have hn : r.1 j≠0 := by simpa using List.find?_some hj
      let ts := rs.map (reduce r j)
      have tw : ∀ s∈ts,holds s w := by
        intro z hz
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
        change dot (reduce r j s).1 w=_
        rw [eval_reduce,show dot s.1 w=s.2 from ht s hs,show dot r.1 w=r.2 from hr]
        rfl
      obtain ⟨x,hx,hxs⟩ := solve_witness ts w tw
      let y := put x j ((r.2-dot r.1 x)/r.1 j)
      have first : holds r y := by
        unfold holds;rw [show dot r.1 y=_ from eval_put ..]
        field_simp;ring
      refine ⟨y,by rw [solve,hj];change (solve ts).map _=_;rw [hx];rfl,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact first
      · have eq := hxs (reduce r j s) (List.mem_map_of_mem hs)
        change dot (reduce r j s).1 x=_ at eq
        have zero : (reduce r j s).1 j=0 := by simp [reduce,hn]
        have eqy : dot (reduce r j s).1 y=(reduce r j s).2 := by
          change dot _ (put _ _ _)=_;rw [eval_put,zero,zero_mul,add_zero];exact eq
        rw [eval_reduce,show dot r.1 y=r.2 from first] at eqy
        exact sub_left_inj.mp eqy
termination_by rs.length
decreasing_by all_goals simp_all [List.length_map]

end Foundations.ThresholdSpanEliminate
