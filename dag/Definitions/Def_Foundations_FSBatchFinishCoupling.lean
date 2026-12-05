import Definitions.Def_Foundations_FSBatchCoveredCoupling

/-! # ROM batch coupling through the final parallel-CCA continuation
For every record vector actually sampled at the stop, all coordinates have the
required replay support. A statistical error on the whole decryption batch
adds to the retry error through the remaining guest computation, including
branches that never submit a legal batch. -/
namespace Foundations.FSBatchFinishCoupling
open SigabaNeo Cslib ROM FSCCASaved FSCCABatchResume FiatShamirROMParallelCCA
open FSCCAReplayRecords FSCCAPublicFinish FSElGamalPublicBatch Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
variable (f : Word → Word → Word → List Word → Option Word)
theorem source (A : Machine 3) (n : ℕ) (x : Prefix A) (hx : x∈(draw h p I b f A n).support) (i : Fin A.time) :
    x.2.2 i∈(sample h p I b f x.1.1 n (logOf x.2.1).1 (eligible h x.2.1.2[i.val]?)).support := by
  unfold FSCCAPublicFinish.draw at hx
  obtain ⟨k,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp hx
  obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hk
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  let μ := fun j : Fin A.time => sample h p I b f k.1.1 n (logOf r).1 (eligible h r.2[j.val]?)
  change v i∈(μ i).support
  rw [←piFin_map_eval μ i]
  exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩
theorem continuation (A : Machine 3) (n : ℕ) (batch : Word → (Fin A.time → Record) → Frames Word → Batch)
    (δ : ℝ≥0∞)
    (agree : ∀ x ∈ (draw h p I b f A n).support, (∀ i,missed (x.2.2 i)=false) →
      ∀ xs s k, x.2.1.1=.inr (xs,s,k) →
        CloseTo (decrypt h p I x.1.2 xs s.oracle) (batch x.1.1 x.2.2 x.2.1.2 xs s.oracle) δ) :
    CloseTo (game h p I b A (fun _ => decrypt h p I)) ((draw h p I b f A n).bind (simulated h p I b A batch))
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))+δ) := by
  classical
  rw [←stable h p I b f A n]
  let bad : Set (Prefix A) := {x | ∃ i,missed (x.2.2 i)=true}
  let mid (x : Prefix A) := if x∈bad then simulated h p I b A batch x else real h p I b A x
  have first : CloseTo ((draw h p I b f A n).bind (real h p I b A)) ((draw h p I b f A n).bind mid)
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))) := by
    apply (Interactive.CloseTo.bind_of_eq_on _ _ _ bad (fun x _ e => by simp [mid,e])).mono
    change (draw h p I b f A n).toOuterMeasure ((fun x => x.2.2) ⁻¹' {v | ∃ i,missed (v i)=true})≤_
    rw [←PMF.toOuterMeasure_map_apply,marginal]
    exact FSCCAReplayRecords.bound h p I b f A n
  apply first.trans
  apply CloseTo.bind_right
  intro x hx
  by_cases e : x∈bad
  · simp only [mid,if_pos e]
    exact (CloseTo.refl _).mono bot_le
  · simp only [mid,if_neg e,real,simulated,finish]
    have good (i) : missed (x.2.2 i)=false := Bool.eq_false_iff.mpr (fun eq => e ⟨i,eq⟩)
    cases eq : x.2.1.1 with
    | inl r => exact (CloseTo.refl _).mono bot_le
    | inr r =>
      obtain ⟨xs,s,k⟩ := r
      exact (agree x hx good xs s k eq).bind_left _
end Foundations.FSBatchFinishCoupling
