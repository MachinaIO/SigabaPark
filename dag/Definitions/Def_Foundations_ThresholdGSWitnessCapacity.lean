import Definitions.Def_Foundations_ThresholdGSWitnessSession

/-! # Explicit public workspace for the GS proof-game batch
The proof-game host may keep arbitrary state and correlate its replies across rows.
Only the public reply width is used to size the tape. -/
namespace Foundations.ThresholdGSWitnessCapacity
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSWitnessSession
variable {σ : Type}

def slot (Q w L : ℕ) := Q + 8*(w+L+1)+16
def capacity (Q w L K : ℕ) := 100*((K+1)*slot Q w L+1)

private theorem vectors (js : List Job) (Q w : ℕ)
    (ok : ∀ j∈js,j.1.length=Q ∧ j.2.length=w) :
    (queries js).length=js.length*Q ∧ (shares js).length=js.length*(2*w+1) := by
  induction js with
  | nil => simp [queries,shares,encodeTuple_nil]
  | cons j js ih =>
    have h := ok j (by simp)
    obtain ⟨hq,hz⟩ := ih (fun i hi => ok i (by simp [hi]))
    change (j.1++queries js).length=_ ∧ (MultiTapeTM.frame j.2 ++ shares js).length=_
    simp [h,hq,hz,Nat.add_mul];omega

private theorem room (Q w L K : ℕ) (js : List Job) (a : Word)
    (ok : ∀ j∈js,j.1.length=Q ∧ j.2.length=w) (count : js.length ≤ K)
    (used : a.length ≤ K*slot Q w L) :
    (encodeTuple [store js a,[]]).length ≤ capacity Q w L K := by
  obtain ⟨hq,hz⟩ := vectors js Q w ok
  have h₁ := Nat.mul_le_mul count (show Q ≤ slot Q w L by unfold slot;omega)
  have h₂ := Nat.mul_le_mul count (show 2*w+1 ≤ slot Q w L by unfold slot;omega)
  simp only [store,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,hq,hz,Nat.add_zero,capacity,Nat.add_mul,Nat.one_mul]
  omega

theorem sufficient (Q w L K : ℕ) (O : Host σ)
    (bound : ∀ q s r,r∈(O (0,q) s).support → r.1.length≤L)
    (js : List Job) (a : Word) (s : σ) (ok : ∀ j∈js,j.1.length=Q ∧ j.2.length=w)
    (count : js.length≤K) (budget : a.length + js.length*slot Q w L ≤ K*slot Q w L) :
    Fits Q w (capacity Q w L K) L O js a s := by
  induction js generalizing a s with
  | nil => exact .done _ _ (room _ _ _ _ [] _ ok count (by simpa using budget))
  | cons j js ih =>
    have hw := ok j (by simp)
    have tail : ∀ i∈js,i.1.length=Q ∧ i.2.length=w := fun i hi => ok i (by simp [hi])
    have le : js.length≤K := by simp at count;omega
    have use : a.length≤K*slot Q w L := by omega
    refine .next hw.1 hw.2 (room _ _ _ _ _ _ ok count use) ?_ ?_
    · intro y hy
      have h := bound _ _ y hy
      obtain ⟨hq,hz⟩ := vectors js Q w tail
      have h₁ := Nat.mul_le_mul le (show Q ≤ slot Q w L by unfold slot;omega)
      have h₂ := Nat.mul_le_mul le (show 2*w+1 ≤ slot Q w L by unfold slot;omega)
      have small : 2*w+1+L ≤ slot Q w L := by unfold slot;omega
      refine ⟨h,?_⟩
      simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,hq,hz,Nat.add_zero,MultiTapeTM.length_frame,hw.2,capacity,Nat.add_mul,Nat.one_mul]
      omega
    · intro y hy
      have h := bound _ _ y hy
      apply ih _ _ tail le
      simp only [ThresholdGSWitnessSession.push,List.length_append,MultiTapeTM.length_frame,PRFMAC.length_two,hw.2]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at budget
      have small : 2*(2*w+2*y.1.length+2)+1 ≤ slot Q w L := by unfold slot;omega
      omega

theorem physical (Q w L : ℕ) (O : Host σ) (js : List Job) (s : σ)
    (bound : ∀ q st r,r∈(O (0,q) st).support → r.1.length≤L)
    (ok : ∀ j∈js,j.1.length=Q ∧ j.2.length=w) :
    let B := capacity Q w L js.length
    (ThresholdGSWitnessBatch.machine Q w B js.length (store js []).length L).runWith O (store js []) s=calls O js [] s := by
  intro B
  apply execution
  · exact sufficient _ _ _ _ O bound js [] s ok le_rfl (by simp)
  · have h := room Q w L js.length js [] ok le_rfl (by simp)
    simpa only [PRFMAC.length_two,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using h

end Foundations.ThresholdGSWitnessCapacity
