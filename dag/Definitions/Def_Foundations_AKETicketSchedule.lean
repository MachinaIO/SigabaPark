import Definitions.Def_Foundations_AKETicketCollision
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Languages.Probabilistic.Presample

/-! # Adaptive dummy-ticket ciphertext scheduling under a hidden long-term key
For one recipient, encryptions of the dummy can be sampled before the run.
The repeated-ciphertext bound averages over the hidden key after bounding
its entire sample schedule. It applies to arbitrary adaptive readers even
when the adversary decides which tickets it will use based on earlier replies.
-/
namespace Foundations.AKETicketSchedule
open SigabaNeo Cslib Probability.PMF AKEPartner AKETicketCollision

noncomputable def repeatMass (D : PMF W) := ∑' w, D w * D w

theorem birthday (D : PMF W) (t : ℕ) :
    (iid D t).toOuterMeasure {xs | ¬ Function.Injective xs} ≤ (t.choose 2 : ℕ)*repeatMass D := by
  classical
  induction t with
  | zero => simp [iid,Function.Injective]
  | succ t ih =>
    let B : Set (Fin t → W) := {xs | ¬ Function.Injective xs}
    have step (w : W) :
        ((iid D t).map (Fin.cons w)).toOuterMeasure {xs | ¬Function.Injective xs} ≤
          (t:ENNReal)*D w+(iid D t).toOuterMeasure B := by
      rw [PMF.toOuterMeasure_map_apply]
      let E (i : Fin t) := {xs : Fin t → W | xs i ∈ ({w}:Set W)}
      have inc : Fin.cons w ⁻¹' {xs | ¬Function.Injective xs} ⊆ (⋃ i,E i) ∪ B := by
        intro xs hn
        by_contra absent
        apply hn
        apply Fin.cons_injective_iff.mpr
        constructor
        · rintro ⟨j,hj⟩
          exact absent (Or.inl (Set.mem_iUnion.mpr ⟨j,hj⟩))
        · by_contra h
          exact absent (Or.inr h)
      apply ((iid D t).toOuterMeasure.mono inc).trans
      apply (MeasureTheory.measure_union_le (μ:=(iid D t).toOuterMeasure) _ _).trans
      apply add_le_add_left
      apply (MeasureTheory.measure_iUnion_fintype_le (iid D t).toOuterMeasure E).trans
      have h (i : Fin t) : (iid D t).toOuterMeasure (E i)=D w :=
        (toOuterMeasure_iid_eval D i {w}).trans (PMF.toOuterMeasure_apply_singleton ..)
      simp [h]
    change (D.bind _).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply]
    apply (tsum_le_tsum (fun w => mul_le_mul_right (step w) _)).trans
    simp only [mul_add,tsum_add,←mul_assoc]
    simp_rw [mul_comm (D _) (t:ENNReal),mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,D.tsum_coe,one_mul,Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.cast_add,add_mul]
    exact add_le_add_right ih _

noncomputable def schedule (p : Cipher.Params) (I : Impl Cipher.sig) (x : W) (t : ℕ) :=
  (uniformWord p.keyLen).bind fun k => iid (Cipher.enc p I k x) t

theorem repeated (p : Cipher.Params) (I : Impl Cipher.sig) (x : W) (t : ℕ) :
    (schedule p I x t).toOuterMeasure {xs | ¬Function.Injective xs} ≤
      (t.choose 2 : ℕ)*(pairs p I x x).toOuterMeasure {z | z.1=z.2} := by
  classical
  unfold schedule pairs
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum;intro k
  dsimp only
  rw [mul_left_comm]
  apply mul_le_mul_right
  apply (birthday ..).trans_eq
  congr 1
  unfold repeatMass
  rw [PMF.toOuterMeasure_bind_apply]
  apply tsum_congr;intro c
  rw [PMF.toOuterMeasure_map_apply]
  change _ = _ * (Cipher.enc p I k x).toOuterMeasure {d | c=d}
  simp [show {d : W | c=d}={c} by ext; simp [eq_comm],PMF.toOuterMeasure_apply_singleton]

theorem presample {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (x : W) (A : Machine 7)
    (reader : W → W → Fin 7 × W → StateT S PMF W) (input : W) (s : S) :
    (uniformWord p.keyLen).bind (fun k => A.runWith (fun q v => (Cipher.enc p I k x).bind
      (fun c => reader k c q v)) input s) =
    (uniformWord p.keyLen).bind (fun k => (iid (Cipher.enc p I k x) A.time).bind (fun xs =>
      (ProbOracleComp.runWith (OracleComp.withSampleList [] (reader k))
        (A.machine.runOracle A.time input) (s,List.ofFn xs)).map (fun r => (r.1,r.2.1)))) := by
  apply Probability.PMF.bind_congr_on_support
  intro k _
  have h := (A.machine.query_bounds_runOracle A.time input).1.run_interpret_presample
    (Cipher.enc p I k x) [] (reader k) s
  rw [PMF.bind_map] at h
  exact h.symm

end Foundations.AKETicketSchedule
