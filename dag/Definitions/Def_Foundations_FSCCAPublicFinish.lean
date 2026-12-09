import Definitions.Def_Foundations_FSCCAReplayRecords

/-! # Substituting a record-dependent public batch in the complete ROM CCA output
The continuation receives the concrete retry records, live frames, batch and
shared oracle. Replacing real decryption on successful records changes the
full output by at most the summed replay error, with no conditioning loss. -/
namespace Foundations.FSCCAPublicFinish
open SigabaNeo Cslib ROM FiatShamirROMParallelCCA FSCCASaved FSCCABatchResume
open FSCCAReplayRecords FSElGamalPublicBatch
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
variable (f : Word → Word → Word → List Word → Option Word)
abbrev Prefix (A : Machine 3) := (Word × Word) × (Halt Word × Frames Word) × (Fin A.time → Record)
noncomputable def draw (A : Machine 3) (n : ℕ) : PMF (Prefix A) :=
  (ROMPKE.keyGen h p I empty).bind fun k =>
    (FSCCABatchResume.pause h p I b k.1.1 (A.machine.runOracle A.time (PKE.view p k.1.1)) ⟨false,[],k.2⟩).bind fun r =>
      (piFin (fun i : Fin A.time => sample h p I b f k.1.1 n (logOf r).1 (eligible h r.2[i.val]?))).map fun v => (k.1,r,v)
theorem marginal (A : Machine 3) (n : ℕ) :
    (draw h p I b f A n).map (fun x => x.2.2)=records h p I b f A n := by
  have ident {α : Type} (μ : PMF α) : μ.map (fun x => x)=μ := PMF.map_id _
  simp only [draw,records,PMF.map_bind,PMF.map_comp,Function.comp_def,ident]
noncomputable def real (A : Machine 3) (x : Prefix A) := finish h p I b x.1.1 (fun _ => decrypt h p I x.1.2) x.2.1
noncomputable def simulated (A : Machine 3) (batch : Word → (Fin A.time → Record) → Frames Word → Batch)
    (x : Prefix A) := finish h p I b x.1.1 (batch x.1.1 x.2.2) x.2.1
theorem stable (A : Machine 3) (n : ℕ) :
    (draw h p I b f A n).bind (real h p I b A)=game h p I b A (fun _ => decrypt h p I) := by
  unfold draw real game
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,PMF.bind_const]
  apply congrArg (PMF.bind _);funext k
  exact full h p I b k.1.1 (decrypt h p I k.1.2) (A.machine.runOracle A.time (PKE.view p k.1.1)) ⟨false,[],k.2⟩
theorem error (A : Machine 3) (n : ℕ) (batch : Word → (Fin A.time → Record) → Frames Word → Batch)
    (consistent : ∀ x ∈ (draw h p I b f A n).support, (∀ i, missed (x.2.2 i)=false) →
      ∀ xs s k, x.2.1.1=.inr (xs,s,k) →
        decrypt h p I x.1.2 xs s.oracle=batch x.1.1 x.2.2 x.2.1.2 xs s.oracle) :
    CloseTo (game h p I b A (fun _ => decrypt h p I)) ((draw h p I b f A n).bind (simulated h p I b A batch))
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))) := by
  rw [←stable h p I b f A n]
  let bad : Set (Prefix A) := {x | ∃ i,missed (x.2.2 i)=true}
  apply (Interactive.CloseTo.bind_of_eq_on _ _ _ bad ?_).mono
  · change (draw h p I b f A n).toOuterMeasure ((fun x => x.2.2) ⁻¹' {v | ∃ i,missed (v i)=true})≤_
    rw [←PMF.toOuterMeasure_map_apply,marginal]
    exact FSCCAReplayRecords.bound h p I b f A n
  · intro x hx ok
    have no (i) : missed (x.2.2 i)=false := Bool.eq_false_iff.mpr (fun e => ok ⟨i,e⟩)
    unfold real simulated finish
    cases eq : x.2.1.1 with
    | inl v => rfl
    | inr v => obtain ⟨xs,s,k⟩ := v;simp only [consistent x hx no xs s k eq]
end Foundations.FSCCAPublicFinish
