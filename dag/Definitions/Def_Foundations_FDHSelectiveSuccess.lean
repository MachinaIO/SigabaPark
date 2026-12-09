import Definitions.Def_Foundations_FDHPlantedInverter
import CslibFrontier.Probability.PMF.EventBind

/-! # One-way success of a native selective FDH reduction in the ROM
The actual TDF challenge samples the key, root and forward image. The event
counts a canonical target forgery under the fixed selected public key. -/
namespace Foundations.FDHSelectiveSuccess
open SigabaNeo Cslib ROM FDHPlantedInverter ROMKDF
open scoped ENNReal
noncomputable def transcripts (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig)
    (m input : Word) (A : Machine 2) (f : Word → Word) :=
  (TDF.draw p i).bind fun t =>
    (A.runWith (simulated h f m) input (FDHChallengeCache.seed m t.y)).map (fun r => (t,r.1))

private theorem decodeMass (N : ℕ) (w m x : Word) (eq : w=encodeTuple [m,x])
    (bound : (encodeTuple [m,x]).length≤N) :
    1 ≤ (((SlotTape.machine N 1).run w).map (fun z => (z,id x))).toOuterMeasure
      {a | (fun r : Word × Word => r.1=r.2) a} := by
  rw [eq,SlotTape.law N 1 [m,x] bound]
  simp [PMF.pure_map,PMF.toOuterMeasure_pure_apply]

private theorem kernel (μ : PMF (Word × State)) (N : ℕ) (t : TDF.Instance) (pk m : Word)
    (key : t.pk=pk) (fit : ∀ r∈μ.support,r.1.length≤N) :
    (μ.map (fun r => (t,r.1))).toOuterMeasure {v | v.1.pk=pk ∧ v.2=encodeTuple [m,v.1.x]} ≤
    ((μ.bind fun r => (SlotTape.machine N 1).run r.1).map (fun z => (z,id t.x))).toOuterMeasure
      {a | a.1=a.2} := by
  rw [PMF.map_bind,PMF.toOuterMeasure_map_apply]
  apply le_trans _ (Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal μ _
    {r | r.1=encodeTuple [m,t.x]} _ le_rfl (s₂:=1) ?_)
  · simp [key,Set.preimage]
  intro r hr eq
  change r.1=encodeTuple [m,t.x] at eq
  exact decodeMass N r.1 m t.x eq (eq ▸ fit r hr)

set_option maxHeartbeats 1000000 in
theorem success (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk m input : Word)
    (A : Machine 2) (V : ℕ) (f : Word → Word)
    (law : ∀ a,a.length≤h.outLen → f a∈(TDF.eval p i pk a).support) (hm : m.length≤h.maxInput)
    (valid : ∀ t∈(TDF.draw p i).support,t.pk=pk → t.y.length=h.outLen ∧ (TDF.view p t).length≤V) :
    prob (transcripts h p i m input A f) (fun r => r.1.pk=pk ∧ r.2=encodeTuple [m,r.1.x]) ≤
      TDF.owAdv p i (inverter h p i pk m input A V) := by
  unfold TDF.owAdv TDF.powAdv TDF.powGame transcripts prob
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro t
  by_cases supp : t∈(TDF.draw p i).support
  · apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases key : t.pk=pk
    · obtain ⟨hy,room⟩ := valid t supp key
      rw [inverts h p i pk m input A V t f law hm hy room]
      apply kernel _ A.time t pk m key
      intro r hr
      exact Turing.MultiTapePTM.length_output_runOracle_le _ _ _ _ _ _ _ hr
    · apply le_trans _ (zero_le : (0:ℝ≥0∞) ≤ _)
      simp [PMF.toOuterMeasure_map_apply,Set.preimage,key]
  · simp [PMF.mem_support_iff] at supp
    dsimp only
    rw [supp,zero_mul,zero_mul]
end Foundations.FDHSelectiveSuccess
