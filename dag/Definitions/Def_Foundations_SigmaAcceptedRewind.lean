import Definitions.Def_Foundations_SigmaLabeledRewind
import CslibFrontier.Probability.PMF.UniformPoint

/-! # Rewinding with an atom bound only for successful transcripts
A malformed or aborted execution may output one constant on every challenge.
Give failed executions independent dummy labels in a disjoint copy of the
challenge space. This preserves both real machine experiments, and charges
collisions only to the actual successful challenge atoms. -/
namespace Foundations.SigmaAcceptedRewind
open SigabaNeo Cslib Turing MultiTapeMachine SigmaMachineRewind Probability.PMF
open scoped ENNReal
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (tag : W → C) (ok : W → Bool)
noncomputable def markWord (a : W) : PMF ((Bool × C) × W) :=
  if ok a then PMF.pure ((true,tag a),a) else (uniformOfFintype C).map fun c => ((false,c),a)
noncomputable def marked (D : PMF W) := D.bind (markWord tag ok)
noncomputable def visible (a : W) := if ok a then some (tag a) else none

theorem words (D : PMF W) : (marked tag ok D).map Prod.snd=D := by
  rw [marked,PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure D]
  apply Probability.PMF.bind_congr_on_support
  intro a _
  cases h : ok a <;> simp [markWord,h,PMF.map_comp,Function.comp_def,fixed_map]

theorem fibers (D : PMF W) (u : Bool × C) (hu : u∈((marked tag ok D).map Prod.fst).support) (a : W)
    (ha : a∈(conditionalSnd (marked tag ok D) u).support) :
    a∈D.support ∧ (ok a=true → u=(true,tag a)) := by
  rw [mem_support_conditionalSnd_iff _ _ hu,marked,PMF.mem_support_bind_iff] at ha
  obtain ⟨b,hb,h⟩ := ha
  cases o : ok b with
  | true =>
    simp only [markWord,o,ite_true,PMF.mem_support_pure_iff,Prod.mk.injEq] at h
    obtain ⟨eq,rfl⟩ := h
    exact ⟨hb,fun _ => eq⟩
  | false =>
    simp only [markWord,o,Bool.false_eq_true,ite_false,PMF.mem_support_map_iff] at h
    obtain ⟨c,_,e⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hb,by simp [o]⟩

theorem atom (D : PMF W) (κ : ℝ) (floor : ((Fintype.card C : ℝ≥0∞)⁻¹).toReal ≤ κ)
    (hit : ∀ c,(D.map (visible tag ok) (some c)).toReal ≤ κ) (c : Bool × C) :
    (((marked tag ok D).map Prod.fst) c).toReal ≤ κ := by
  obtain ⟨b,c⟩ := c
  simp only [marked,PMF.map_bind,PMF.bind_apply]
  cases b with
  | true =>
    apply le_trans _ (hit c)
    rw [←PMF.bind_pure_comp,PMF.bind_apply]
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((D.map (visible tag ok)).coe_le_one _))
    apply tsum_le_tsum
    intro a
    apply mul_le_mul_right
    cases o : ok a
    · simp [markWord,visible,o,PMF.map_comp,Function.comp_def,PMF.map_apply,PMF.pure_apply]
    · simp [markWord,visible,o,PMF.pure_apply,eq_comm]
  | false =>
    apply le_trans _ floor
    apply ENNReal.toReal_mono (by simp)
    rw [←one_mul (Fintype.card C : ℝ≥0∞)⁻¹,← D.tsum_coe,← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro a
    apply mul_le_mul_right
    cases o : ok a
    · simp only [markWord,o,Bool.false_eq_true,ite_false,PMF.map_comp,Function.comp_def]
      rw [PMF.map_apply]
      simpa [eq_comm] using (uniformOfFintype_apply C c).le
    · simp [markWord,o,PMF.pure_apply]

theorem reduction {k n : ℕ} (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (x : W) (F : Machine) (win : W → Bool) (κ : ℝ) (floor : ((Fintype.card C : ℝ≥0∞)⁻¹).toReal ≤ κ)
    (hit : ∀ s∈(first N stop T x).support,∀ c,((rest N x s).map (visible tag ok) (some c)).toReal ≤ κ)
    (sound : ∀ s∈(first N stop T x).support,∀ a∈(rest N x s).support,∀ b∈(rest N x s).support,
      ok a=true → ok b=true → tag a≠tag b → ((F.run (encodeTuple [a,b])).map win) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map win true).toReal := by
  let J := fun s => marked tag ok (rest N x s)
  apply security N stop T x F ok win (fun s => (J s).map Prod.fst) (fun s => conditionalSnd (J s)) κ
    (fun s hs => atom tag ok _ κ floor (hit s hs))
  · intro s _
    have e := congrArg (fun (μ : PMF ((Bool × C) × W)) => μ.map Prod.snd) (bind_conditionalSnd (J s))
    have ident (μ : PMF W) : μ.map (fun x => x)=μ := PMF.map_id μ
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,ident,J,words] at e
    exact e.symm
  · intro s hs c hc d hd a ha b hb oa ob ne
    obtain ⟨a',e⟩ := fibers tag ok _ c hc a ha
    obtain ⟨b',f⟩ := fibers tag ok _ d hd b hb
    apply sound s hs a a' b b' oa ob
    intro eq;apply ne;rw [e oa,f ob,eq]
end Foundations.SigmaAcceptedRewind
