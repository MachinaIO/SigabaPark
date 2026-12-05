import Definitions.Def_Foundations_MerklePuzzleSecretView

/-! # Averaging the secret bound over adaptive ideal-cipher transcripts

A posterior bound for every attainable public view implies a bound on
unexposed, correct guesses over the full experiment. Aborts are included in
the view. The result charges the actual number of oracle queries.
-/
namespace Foundations.MerklePuzzleGuessBound
open MerklePuzzleSecretView MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains

private theorem partition {Ω X : Type} [Fintype Ω] (D : PMF Ω) (look : Ω → X)
    (event : Ω → Prop) : ∃ views : Finset X,
      (∀ w, look w ∈ views) ∧
      D.toOuterMeasure {w | event w} = ∑ v ∈ views, D.toOuterMeasure {w | look w=v ∧ event w} := by
  classical
  let vs := Finset.univ.image look
  refine ⟨vs,fun w => Finset.mem_image_of_mem _ (Finset.mem_univ w),?_⟩
  let s := Finset.univ.filter event
  have all : (s : Set Ω) = {w | event w} := by ext; simp [s]
  have each (v : X) : ((s.filter (fun w => look w=v) : Finset Ω) : Set Ω) =
      {w | look w=v ∧ event w} := by ext; simp [s,and_comm]
  simp only [← all,← each,PMF.toOuterMeasure_apply_finset]
  exact (Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_image_of_mem look (Finset.mem_univ w)) D).symm

theorem average {Ω X : Type} [Fintype Ω] (D : PMF Ω) (look : Ω → X) (event : Ω → Prop)
    (N : ℕ) (h : ∀ v, N * D.toOuterMeasure {w | look w=v ∧ event w} ≤
      D.toOuterMeasure {w | look w=v}) :
    N * D.toOuterMeasure {w | event w} ≤ 1 := by
  classical
  obtain ⟨vs,_,eq⟩ := partition D look event
  rw [eq,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun v _ => h v)).trans ?_
  have mass (v : X) : D.toOuterMeasure {w | look w=v} = (D.map look) v := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply];rfl
  simp only [mass,← PMF.toOuterMeasure_apply_finset]
  exact ((D.map look).toOuterMeasure_mono (Set.subset_univ _)).trans_eq
    (((D.map look).toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _))

theorem length_log {K M : Type} (ask : Ask K M) (E : Tables K M) (Q : ℕ) :
    (log ask E Q).length≤Q := by
  induction Q with
  | zero => rfl
  | succ q ih =>
    simp only [log]; split <;> first | exact Nat.le_succ_of_le ih | exact Nat.succ_le_succ ih

theorem unexposed_bound {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (guess : View K I M → M) :
    let D := Cslib.Probability.PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    ((Fintype.card M - (1+Fintype.card I+Q) : ℕ) : ENNReal) *
      D.toOuterMeasure {s | let v := look s
                            guess v ∉ exposed zero label v ∧ s.2 (perm j)=guess v} ≤ 1 := by
  classical
  intro D look
  apply average D look
  intro v
  by_cases e : ∃ s, look s=v
  · obtain ⟨s,hs⟩ := e
    have hl : v.2.length≤Q := hs ▸ length_log _ _ Q
    by_cases fresh : guess v ∉ exposed zero label v
    · have seteq : {w : Sample K M I | look w=v ∧
          (guess (look w) ∉ exposed zero label (look w) ∧ w.2 (perm j)=guess (look w))} =
          {w | look w=v ∧ w.2 (perm j)=guess v} := by ext w; by_cases h : look w=v <;> simp [h,fresh]
      rw [seteq]
      have lower := unseen_card zero label v
      have count : Fintype.card M-(1+Fintype.card I+Q) ≤ (exposed zero label v)ᶜ.card := by omega
      refine (mul_le_mul' (Nat.cast_le.mpr count) le_rfl).trans ?_
      apply sum_fibres_le D look (fun w => w.2 (perm j)) v (exposed zero label v)ᶜ (guess v)
      intro b hb
      exact equal_mass zero label perm j ask Q v (guess v) b ((unexposed ..).1 fresh)
        ((unexposed ..).1 (Finset.mem_compl.mp hb))
    · have empty : {w : Sample K M I | look w=v ∧
          (guess (look w) ∉ exposed zero label (look w) ∧ w.2 (perm j)=guess (look w))} = ∅ := by
        ext w; by_cases h : look w=v <;> simp [h,fresh]
      rw [empty]; simp
  · have empty : {w : Sample K M I | look w=v ∧
          (guess (look w) ∉ exposed zero label (look w) ∧ w.2 (perm j)=guess (look w))} = ∅ := by
        ext w; simp [show look w ≠ v from fun h => e ⟨w,h⟩]
    rw [empty]; simp

end Foundations.MerklePuzzleGuessBound
