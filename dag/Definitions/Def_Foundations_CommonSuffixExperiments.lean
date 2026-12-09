import Definitions.Def_Foundations_CommonSuffixMachine

/-! # Acceptance laws of the native common-suffix probe -/
namespace Foundations.CommonSuffixExperiments
open SigabaNeo Cslib CommonSuffixMachine PrefixFreePRF HashExtensionBlock HashExtensionPair
abbrev Blk (n : ℕ) := Cslib.BitString n

theorem ideal_draws (n : ℕ) (ms : List Msg) :
    draws (fun _ => uniformWord n) ms =
      (Probability.PMF.uniformOfFintype (Fin ms.length → Blk n)).map (fun f => List.ofFn (PRF.funWord ∘ f)) := by
  induction ms with
  | nil =>
    simp only [draws,List.length_nil,List.ofFn_zero]
    exact (PMF.map_const ..).symm
  | cons m ms ih =>
    rw [draws,ih,List.length_cons]
    change (((Probability.PMF.uniformOfFintype (Blk n)).map PRF.funWord).bind _) = _
    rw [PMF.bind_map]
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (ms.length+1) => Blk n)),
      PMF.map_comp,← Probability.PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext x
    apply congrArg (fun g => (Probability.PMF.uniformOfFintype (Fin ms.length → Blk n)).map g)
    funext f
    simp [Fin.consEquiv,List.ofFn_succ]

theorem real_draws (p : Params) (I : Impl PRF.sig) (k : W) (ms : List Msg) :
    draws (eval p I k) ms = PMF.pure (ms.map (value p I k)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [draws,(pure_eval p I k m).choose_spec,PMF.pure_bind,ih,PMF.pure_map];rfl

theorem accept (p : Params) (law : PMF (Msg → PMF W)) (ms : List Msg)
    (valid : ∀ m∈ms,m≠[] ∧ IsInput p m) (uniq : ms.Nodup)
    (compat : ∀ a∈ms,∀ b∈ms,¬ProperPrefix a b)
    (wf : ∀ g∈law.support,∀ m∈ms,∀ y∈(g m).support,y.length=p.outLen) :
    outputsOne (pfExp p law (CommonSuffixMachine.probe p ms)) =
      ((law.bind fun g => (draws g ms).map (fun ys => decide (¬ys.Nodup))) true).toReal := by
  have out (D : PMF (W × CommonSuffixMachine.Table)) :
      outputsOne D = ((D.map Prod.fst) [true]).toReal := by
    unfold outputsOne prob
    rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply];rfl
  rw [out,pfExp,PMF.map_bind]
  have eq : (law.bind fun g => ((CommonSuffixMachine.probe p ms).runWith (pfOracle p g) (paramsWord p) []).map Prod.fst) =
      (law.bind fun g => (draws g ms).map (fun ys => decide (¬ys.Nodup))).map (fun b => [b]) := by
    rw [PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro g hg
    rw [prob_output p g ms valid uniq compat (wf g hg),PMF.map_comp]
    rfl
  rw [eq,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have hs : (fun b : Bool => [b]) ⁻¹' {[true]} = {true} := by ext b; simp
  rw [hs,PMF.toOuterMeasure_apply_singleton]

theorem birthday (p : Params) (ms : List Msg) (valid : ∀ m∈ms,m≠[] ∧ IsInput p m) (uniq : ms.Nodup)
    (comp : ∀ a∈ms,∀ b∈ms,¬ProperPrefix a b) :
    outputsOne (pfExp p (idealFun p) (CommonSuffixMachine.probe p ms)) ≤ (ms.length.choose 2:ℝ)/2^p.outLen := by
  rw [accept p _ ms valid uniq comp (by
    intro g hg m _ y hy
    have eq : g = (fun _ => uniformWord p.outLen) := (PMF.mem_support_pure_iff ..).mp hg
    subst g; exact BitString.length_of_mem_support_uniformList hy),idealFun,PMF.pure_bind,ideal_draws,PMF.map_comp]
  have h := CommonSuffixTest.ideal (Q := ms.length) (Y := Blk p.outLen)
  unfold prob at h
  rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have inj : Function.Injective (PRF.funWord (n := p.outLen)) := fun a b e => by
    simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun p.outLen) e
  have emb (f : Fin ms.length → Blk p.outLen) : Function.Injective (PRF.funWord ∘ f) ↔ Function.Injective f :=
    ⟨fun hi a b eq => hi (congrArg PRF.funWord eq),fun hi => inj.comp hi⟩
  have eq : ((fun ys : List W => decide (¬ys.Nodup)) ∘
      (fun f : Fin ms.length → Blk p.outLen => List.ofFn (PRF.funWord ∘ f))) ⁻¹' {true} =
      {f | ¬Function.Injective f} := by
    ext f
    simp only [Set.mem_preimage,Function.comp_apply,Set.mem_singleton_iff,decide_eq_true_eq,List.nodup_ofFn,emb,Set.mem_setOf_eq]
  rw [eq]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h

end Foundations.CommonSuffixExperiments
