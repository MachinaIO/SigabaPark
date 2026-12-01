import Definitions.Def_Foundations_ThresholdGSReportExecution

/-! # A public workspace bound for the sequential GS report tape
Every proof and every returned programmable state is bounded by the clocked
proof processor. Accumulating a further framed share/proof pair consumes at
most one report slot. The loop workspace is linear in the number of rows. -/
namespace Foundations.ThresholdGSReportCapacity
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSReportLoop ThresholdGSReportExecution
def slot (S : ℕ) := 12*S+12
def cap (S K : ℕ) := 100*((K+1)*slot S+S+1)
noncomputable def scale (M : Machine) (w : ℕ) (b v s : Word) :=
  (OPRFOneMorePairResult.machine M).cost+w+b.length+v.length+s.length+1

private theorem vectors (w S K : ℕ) (rs : List Row) (hw : w ≤ S) (len : rs.length ≤ K)
    (good : ∀ r∈rs,r.1.length=w ∧ r.2.length=w) :
    (frameRows rs).1.length ≤ K*slot S ∧ (frameRows rs).2.length ≤ K*slot S := by
  have val (f : Row → Word) (h : ∀ r∈rs,(f r).length=w) : (encodeTuple (rs.map f)).length ≤ K*slot S := by
    apply (Glue.length_encodeTuple_le _ w ?_).trans
    · rw [List.length_map]
      exact Nat.mul_le_mul len (by unfold slot;omega)
    · intro x hx;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx;exact (h r hr).le
  exact ⟨val Prod.fst (fun r h => (good r h).1),val Prod.snd (fun r h => (good r h).2)⟩

theorem sufficient (M : Machine) (w S K : ℕ) (b v : Word)
    (mc : (OPRFOneMorePairResult.machine M).cost ≤ S) (hw : w ≤ S) (hb : b.length ≤ S) (hv : v.length ≤ S)
    (rs : List Row) (good : ∀ r∈rs,r.1.length=w ∧ r.2.length=w) (len : rs.length ≤ K)
    (s a : Word) (hs : s.length ≤ S) (ha : a.length+rs.length*slot S ≤ K*slot S) :
    Fits M w (cap S K) b v rs s a := by
  induction rs generalizing s a with
  | nil =>
    apply Fits.done
    simp [memory,cursor,frameRows,GGM.length_encodeTuple',cap,Nat.add_mul] at *
    unfold slot at *;omega
  | cons r rs ih =>
    have row := good r (by simp)
    have tail : ∀ t∈rs,t.1.length=w ∧ t.2.length=w := fun t ht => good t (by simp [ht])
    have le : rs.length ≤ K := by simp at len;omega
    obtain ⟨k,z⟩ := vectors w S K rs hw le tail
    have ha' : a.length+rs.length*slot S+slot S ≤ K*slot S := by simpa [Nat.add_mul,Nat.add_assoc] using ha
    have sizes (y : Word × Word) (hy : y∈(step M s b r).support) : y.1.length ≤ S ∧ y.2.length ≤ S := by
      have h := ROMStatefulDriver.sizes M _ y hy
      exact ⟨h.1.trans mc,h.2.trans mc⟩
    refine Fits.next row ?_ ?_ ?_
    · rw [head _ _ _ _ _ _ _ row]
      simp only [tailPacket,args,GGM.length_encodeTuple',List.sum_cons,List.sum_nil,List.length_nil,List.length_cons,
        List.map_cons,List.map_nil,MultiTapeTM.length_frame,row.1,row.2,cap,Nat.add_mul,Nat.one_mul,Nat.add_zero]
      unfold slot at *;omega
    · intro y hy
      obtain ⟨hp,ht⟩ := sizes y hy
      simp only [tailPacket,GGM.length_encodeTuple',List.sum_cons,List.sum_nil,List.length_nil,List.length_cons,
        List.map_cons,List.map_nil,MultiTapeTM.length_frame,row.2,cap,Nat.add_mul,Nat.one_mul,Nat.add_zero]
      unfold slot at *;omega
    · intro y hy
      obtain ⟨hp,ht⟩ := sizes y hy
      apply ih tail le _ _ ht
      simp only [report,List.length_append,MultiTapeTM.length_frame,PRFMAC.length_two,row.2]
      unfold slot at *;omega

theorem physical (M : Machine) (w : ℕ) (b v s : Word) (rs : List Row)
    (good : ∀ r∈rs,r.1.length=w ∧ r.2.length=w) :
    let B := cap (scale M w b v s) rs.length
    (ThresholdGSReportLoop.loop (OPRFOneMorePairResult.machine M) w B rs.length).run (memory w s b rs [] v)=
      fold M b v rs s [] := by
  intro B
  apply execution
  apply sufficient
  all_goals first | exact good | rfl | (simp [scale] <;> omega)

end Foundations.ThresholdGSReportCapacity
