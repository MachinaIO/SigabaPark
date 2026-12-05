import Definitions.Def_Foundations_FSCCABatchResume

/-! # Joint parallel-CCA output and saved-replay failures in the ROM
The real key generation, complete adversary output and per-position failure bits
share one original execution. The output marginal is exactly the stable CCA game,
and the probability of any failed eligible retry is bounded even after averaging
over the correlated key, initial oracle and stopped prefix. -/
namespace Foundations.FSCCACoupledOutput
open Cslib SigabaNeo ROM FiatShamirROMParallelCCA FSCCASaved FSCCABatchResume FSElGamalPublicBatch
open scoped ENNReal
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
variable (f : Word → Word → Word → List Word → Option Word)
noncomputable def flags (A : Machine 3) (n : ℕ) (pk : Word) (r : Halt Word × Frames Word) :=
  Cslib.Probability.PMF.pi fun i : Fin A.time =>
    trial h p I b pk (f pk) n (logOf r).1 (eligible h r.2[i.val]?)

noncomputable def coupled (A : Machine 3) (n : ℕ) :=
  (ROMPKE.keyGen h p I empty).bind fun k =>
    (FSCCABatchResume.pause h p I b k.1.1 (A.machine.runOracle A.time (PKE.view p k.1.1)) ⟨false,[],k.2⟩).bind fun r =>
      (flags h p I b f A n k.1.1 r).bind fun misses =>
        (finish h p I b k.1.1 (fun _ => decrypt h p I k.1.2) r).map fun v => (v,misses)

theorem marginal (A : Machine 3) (n : ℕ) :
    (coupled h p I b f A n).map Prod.fst=game h p I b A (fun _ => decrypt h p I) := by
  unfold coupled game
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map_id,PMF.bind_const]
  apply congrArg (PMF.bind _);funext k
  have mid (m : PMF (Word × Session)) : m.map (fun v => v)=m := PMF.map_id _
  simp only [mid]
  exact (full h p I b k.1.1 (decrypt h p I k.1.2) (A.machine.runOracle A.time (PKE.view p k.1.1)) ⟨false,[],k.2⟩)

theorem misses (A : Machine 3) (n : ℕ) :
    (coupled h p I b f A n).map Prod.snd =
    (ROMPKE.keyGen h p I empty).bind fun k => publicRun h p I b k.1.1 (f k.1.1) A ⟨false,[],k.2⟩ n := by
  unfold coupled
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply congrArg (PMF.bind _);funext k
  rw [publicRun,←prefixLaw,PMF.bind_map]
  apply congrArg (PMF.bind _);funext r
  simp [PMF.map,PMF.bind_const,PMF.bind_pure,flags,logOf,Function.comp_def]

theorem bound (A : Machine 3) (n : ℕ) :
    (coupled h p I b f A n).toOuterMeasure {r | ∃ i,r.2 i=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  change (coupled h p I b f A n).toOuterMeasure (Prod.snd ⁻¹' {r | ∃ i,r i=true}) ≤ _
  rw [←PMF.toOuterMeasure_map_apply,misses,PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' k,(ROMPKE.keyGen h p I empty) k*(A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))) := by
      apply ENNReal.tsum_le_tsum;intro k;apply mul_le_mul' le_rfl;exact failure h p I b k.1.1 (f k.1.1) A _ n
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
end Foundations.FSCCACoupledOutput
