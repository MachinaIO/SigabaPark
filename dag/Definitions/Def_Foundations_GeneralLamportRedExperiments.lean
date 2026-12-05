import Definitions.Def_Foundations_GeneralLamportRedPorts

/-! Composition laws for the compiled PRF schedule and the one-query image port
with closed table and image processors, respectively. Only inputs that actually
arise from the primitive experiments occur in these laws. -/
namespace Foundations.GeneralLamport.Native.Ports
open SigabaNeo Cslib

def TableLaw (a : Config) (A : Machine 1) (C : Machine) :=
  ∀ vs : List W, vs.length=a.ids.length → (∀ v∈vs,v.length=a.p.outLen) →
    C.run vs.flatten=(tableGame a A vs).map encBit

def ImageLaw (a : Config) (A : Machine 1) (j : Position.Idx a) (C : Machine) :=
  ∀ y : W,y.length=a.p.outLen →
    C.run y=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind
      fun t => ProbComp.eval (Inversion.planted a A j y t)

theorem prf_experiment (a : Config) (A : Machine 1) (C : Machine) (hc : TableLaw a A C)
    (law : PMF (W → PMF W)) (h : ∀ g∈law.support,∃ f : W → W,
      (∀ x∈a.ids,g x=PMF.pure (f x)) ∧ (∀ x∈a.ids,(f x).length=a.p.outLen)) :
    PRF.prfExp a.p law (prf a C)=(Hybrid.world a A law).map (fun b => (encBit b,())) := by
  unfold PRF.prfExp Hybrid.world
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  obtain ⟨f,hf,hw⟩ := h g hg
  rw [prf_run a C g f hf hw,Hybrid.run a A g f hf,hc (a.ids.map f) (by simp) (by simpa using hw),PMF.map_comp]
  rfl

theorem prf_gap (a : Config) (A : Machine 1) (C : Machine) (hc : TableLaw a A C) :
    prfAdvantage a A =
      |outputsOne (PRF.prfExp a.p (PRF.realFun a.p a.I) (prf a C))-
       outputsOne (PRF.prfExp a.p (PRF.idealFun a.p) (prf a C))| := by
  have real := prf_experiment a A C hc (PRF.realFun a.p a.I) (by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    have len := BitString.length_of_mem_support_uniformList hk
    exact ⟨a.F k,a.evaluates k len,a.words k len⟩)
  have ideal := prf_experiment a A C hc (PRF.idealFun a.p) (by
    intro g hg
    obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨_,fun x _ => rfl,fun x _ => PRF.funWord_length _⟩)
  have bit (d : PMF Bool) : outputsOne (d.map (fun b => (encBit b,())))=(d true).toReal := by
    unfold outputsOne prob
    rw [PMF.toOuterMeasure_map_apply,← PMF.toOuterMeasure_apply_singleton]
    congr 2;ext b;cases b <;> simp [encBit]
  rw [real,ideal,bit,bit];rfl

theorem ow_experiment (a : Config) (A : Machine 1) (j : Position.Idx a) (C : Machine)
    (hc : ImageLaw a A j C) :
    IterOneWay.iowExp (Lamport.owParams a.level a.p.outLen) a.g (ow a C)=Inversion.game a A j := by
  rw [ow_run,Inversion.game,Inversion.inverter,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    Inversion.challenge,PMF.bind_map,PMF.map_bind]
  congr 1;funext x
  simp only [Function.comp_apply,ProbOracleComp.runWith_sample,ProbComp.eval_bind,ProbComp.eval_uniform,
    PMF.map_comp,Inversion.judge,Option.any_some]
  rw [hc _ (a.images _ (PRF.funWord_length x))];rfl

end Foundations.GeneralLamport.Native.Ports
