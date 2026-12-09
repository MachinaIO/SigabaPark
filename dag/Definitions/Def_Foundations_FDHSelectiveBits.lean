import Definitions.Def_Foundations_FDHSelectiveSuccess
import Definitions.Def_Foundations_FDHPlantedCost

/-! # Selective fixed-key FDH forgery security in the ROM
A canonical candidate that verifies at the planted message costs no
probability when passed to the native inverter. The original TDF challenger
samples the key and image. Key selection and conversion of an adaptive
forger into this selective experiment are separate reductions. -/
namespace Foundations.FDHSelectiveBits
open SigabaNeo Cslib ROM FDHPlantedCost FDHSelectiveSuccess

theorem bound : ∃ K d : ℕ,∀ (u : Args) (f : Word → Word),
    (∀ a,a.length≤u.h.outLen → f a∈(TDF.eval u.p u.i u.pk a).support) →
    Function.Injective f → u.m.length≤u.h.maxInput →
    (∀ t∈(TDF.draw u.p u.i).support,t.pk=u.pk →
      t.x.length≤u.h.outLen ∧ t.y.length=u.h.outLen ∧ (TDF.view u.p t).length≤u.V) →
    TDF.OneWay u.p u.i →
    WinBits u.p.secBits (K*(width u+1)^d)
      (prob (transcripts u.h u.p u.i u.m u.input u.A f)
        (fun r => r.1.pk=u.pk ∧ ∃ z,r.2=encodeTuple [u.m,z] ∧ f z=r.1.y)) := by
  obtain ⟨K,d,paid⟩ := FDHPlantedCost.uniform
  refine ⟨K,d,?_⟩
  intro u f law inj hm valid hard
  let μ := transcripts u.h u.p u.i u.m u.input u.A f
  have step : prob μ (fun r => r.1.pk=u.pk ∧ ∃ z,r.2=encodeTuple [u.m,z] ∧ f z=r.1.y) ≤
      prob μ (fun r => r.1.pk=u.pk ∧ r.2=encodeTuple [u.m,r.1.x]) := by
    unfold prob
    apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    apply μ.toOuterMeasure_mono
    rintro r ⟨⟨key,z,enc,verified⟩,support⟩
    obtain ⟨t,ht,b⟩ := (PMF.mem_support_bind_iff ..).mp support
    obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp b
    have hv := (valid t ht key).1
    have image : t.y∈(TDF.eval u.p u.i t.pk t.x).support := by
      unfold TDF.draw at ht
      obtain ⟨keys,_,root⟩ := (PMF.mem_support_bind_iff ..).mp ht
      obtain ⟨x,_,out⟩ := (PMF.mem_support_bind_iff ..).mp root
      obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp out
      exact hy
    change t.pk=u.pk at key
    rw [key,FDHTDFComponents.eval_point _ _ _ _ _ (law _ hv),PMF.mem_support_pure_iff] at image
    exact ⟨key,enc.trans (by rw [inj (verified.trans image)])⟩
  have win := success u.h u.p u.i u.pk u.m u.input u.A u.V f law hm (fun t ht hk => (valid t ht hk).2)
  exact (mul_le_mul_of_nonneg_left (step.trans win) (by positivity : 0≤(2:ℝ)^u.p.secBits)).trans
    ((hard _).trans (by exact_mod_cast paid u))
end Foundations.FDHSelectiveBits
