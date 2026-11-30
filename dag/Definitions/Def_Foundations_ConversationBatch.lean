import Definitions.Def_Foundations_RevocationTreeBatch
import Definitions.Def_Foundations_ComputationalViews
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Two compiled transcript blocks around a supplied challenge

The real and simulated conversation machines operate on the key input. The
challenge is a saved field, so neither sampler runs on it. The final test
receives the saved fields and then both blocks in their original order. -/
namespace Foundations.ConversationBatch
open SigabaNeo Cslib RevocationTree.Batch
abbrev W := List Bool

noncomputable def machine (R S D : Machine) (F i j saved : ℕ) :=
  RevocationTree.Batch.machine R (RevocationTree.Batch.machine S D F j (saved+i)) F i (j+saved)

theorem calls_length (M : Machine) (xs ys : List W) (hy : ys ∈ (allCalls M xs).support) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y.length ≤ M.time := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := by simpa [allCalls] using hy
    simp
  | cons x xs ih =>
    rw [allCalls,PMF.mem_support_bind_iff] at hy
    obtain ⟨w,hw,h⟩ := hy
    obtain ⟨zs,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    obtain ⟨hl,hlen⟩ := ih zs hz
    exact ⟨by simp [hl],by simpa only [List.forall_mem_cons] using And.intro (MLoop.length_le_time_of_mem_run M x w hw) hlen⟩

theorem law (R S D : Machine) (F : ℕ) (xs ys keep : List W)
    (hr : R.time ≤ F) (hs : S.time ≤ F)
    (len : ∀ z ∈ xs++ys++keep, z.length ≤ F) :
    (machine R S D F xs.length ys.length keep.length).run (encodeTuple (xs++ys++keep)) =
    (allCalls R xs).bind fun a => (allCalls S ys).bind fun b => D.run (encodeTuple (keep++a++b)) := by
  rw [List.append_assoc] at len ⊢
  unfold machine
  rw [← List.length_append (as:=ys) (bs:=keep),run_machine _ _ _ _ _ hr len]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  obtain ⟨e,l⟩ := calls_length R xs a ha
  rw [← e,← List.length_append (as:=keep) (bs:=a),List.append_assoc,run_machine _ _ _ _ _ hs]
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with h|h|h
  · exact len z (by simp [h])
  · exact len z (by simp [h])
  · exact (l z h).trans hr

theorem replicated (M : Machine) (x : W) (n : ℕ) : ∀ {B : Type} (f : List W → PMF B),
    (allCalls M (List.replicate n x)).bind f = TranscriptHybrid.draws (M.run x) n f := by
  induction n with
  | zero => simp [allCalls,TranscriptHybrid.draws]
  | succ n ih =>
    intro B f
    simp only [List.replicate_succ,allCalls,PMF.bind_bind,PMF.bind_map,TranscriptHybrid.draws]
    congr 1; funext w; exact ih _

theorem hybrid_run (R S D : Machine) (F i j : ℕ) (key v : W)
    (hr : R.time ≤ F) (hs : S.time ≤ F) (hk : key.length ≤ F) (hv : v.length ≤ F) :
    let xs := List.replicate i key
    let ys := List.replicate j key
    (machine R S D F i j 2).run (encodeTuple (xs++ys++[key,v])) =
    TranscriptHybrid.draws (R.run key) i (fun a => TranscriptHybrid.draws (S.run key) j
      (fun b => D.run (encodeTuple ([key,v]++a++b)))) := by
  intro xs ys
  have e := law R S D F xs ys [key,v] hr hs (by
    intro z h; simp [xs,ys] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|rfl|rfl <;> assumption)
  simpa only [xs,ys,List.length_replicate,List.length_cons,List.length_nil,replicated] using e

end Foundations.ConversationBatch
