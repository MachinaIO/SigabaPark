import Definitions.Def_Foundations_OPRFJointSession
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! Computational replacement of the joint multiround sender view and receiver
key, followed by authenticated decryption. Random keys are independent
conditional on the sender view and can be replaced by rejection at the
ciphertext-integrity cost. -/
namespace Foundations.OPRFDialogue
open SigabaNeo Cslib AdaptiveOTSessions OTSessionLoop OTMaliciousSender
open scoped ENNReal
noncomputable def substituted (p : Cipher.Params) (key : Word → Word)
    (choices : Word → PMF (Word × Bool)) (x : Word) := (keyLaw p (key x) (choices x)).map
      (fun r => pair (r.1,r.2.2))

theorem replace_keys : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) (mid : Word → PMF Word), bounded i →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine, IndistBits s D.cost
      (D.acceptProb (jointView i x)) (D.acceptProb (mid x))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (sessions (processed i).run i.sessions x)-
      i.test.acceptProb (sessions (fun a => (mid a).bind i.finish.run) i.sessions x)|≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s) := by
  obtain ⟨K,e,hcost⟩ := suffix_cost
  refine ⟨K,e,?_⟩
  intro s i mid hi hs
  let M := processed i
  let alt := fun a => (mid a).bind i.finish.run
  have bound (μ : PMF Word) (z) (hz : z∈(μ.bind i.finish.run).support) : z.length≤ i.B := by
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ElGamalR.length_le_time_of_mem_run i.finish _ _ ha).trans hi.2.2.2
  have hm (x : Word) (_ : x.length≤ i.B) (z) (hz : z∈(M.run x).support) : z.length≤ i.B := by
    rw [show M=(jointM i).andThenLin i.finish from rfl,Machine.run_andThenLin] at hz
    exact bound _ _ hz
  let δ := Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s)
  suffices ∀ t≤ i.sessions,∀ x : Word,x.length≤ i.B →
      |i.test.acceptProb (sessions M.run t x)-i.test.acceptProb (sessions alt t x)|≤t*δ by
    exact this _ le_rfl
  intro t
  induction t with
  | zero => simp [sessions]
  | succ t ih =>
    intro ht x hx
    let D := tailTest M i.test i.B t
    have one := hs x hx (suffix i t)
    rw [suffix,accepted_comp,accepted_comp,← joint_run i hi x hx,← Machine.run_andThenLin] at one
    change IndistBits s _ (D.acceptProb (M.run x)) (D.acceptProb (alt x)) at one
    rw [show D=tailTest M i.test i.B t from rfl,tail_test _ _ _ _ _ hm (hm x hx),
       tail_test _ _ _ _ _ hm (bound (mid x))] at one
    have hop : |i.test.acceptProb ((M.run x).bind (sessions M.run t))-
        i.test.acceptProb ((alt x).bind (sessions M.run t))|≤δ := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,le_div_iff₀ (by positivity),mul_comm]
      exact one.trans (by exact_mod_cast hcost i t (by omega))
    have rest : |i.test.acceptProb ((alt x).bind (sessions M.run t)) -
        i.test.acceptProb ((alt x).bind (sessions alt t))|≤t*δ := by
      unfold Machine.acceptProb
      simp only [PMF.bind_bind,←PMF.toOuterMeasure_apply_singleton]
      apply CSKit.abs_outer_bind_sub_le
      intro w hw
      simpa only [Machine.acceptProb,PMF.toOuterMeasure_apply_singleton] using ih (by omega) w (bound _ _ hw)
    change |_ - i.test.acceptProb ((alt x).bind (sessions alt t))| ≤ _
    apply (abs_sub_le _ (i.test.acceptProb ((alt x).bind (sessions M.run t))) _).trans
    simpa only [sessions,Nat.cast_succ,add_mul,one_mul,add_comm] using add_le_add hop rest

theorem sender_uniform : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) (p : Cipher.Params) (I : Impl AE.sig)
    (key : Word → Word) (choices : Word → PMF (Word × Bool)) (ct : Word → Word)
    (advance : Word × Option Word → PMF Word) (L : ℕ),
    bounded i → AE.CISecure p I → (∀ v,(ct v).length≤L) →
    (∀ v k,i.finish.run (pair (v,k))=((AE.dec p I k (ct v)).map (fun r => (v,result p r))).bind advance) →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine,IndistBits s D.cost (D.acceptProb (jointView i x))
      (D.acceptProb (substituted p key choices x))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (sessions (processed i).run i.sessions x)-
      i.test.acceptProb (sessions (fun a => (ideal p I (key a) ct (choices a)).bind advance) i.sessions x)|≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s)+i.sessions*((forgeryCost L : ℝ)/2^p.secBits) := by
  obtain ⟨K,e,h⟩ := replace_keys
  refine ⟨K,e,?_⟩
  intro s i p I key choices ct advance L hi hc hl hf hs x hx
  have hop := h s i _ hi hs x hx
  apply (abs_sub_le _ _ _).trans (add_le_add hop ?_)
  let mid := fun a => (substituted p key choices a).bind i.finish.run
  let sim := fun a => (ideal p I (key a) ct (choices a)).bind advance
  have stat (a : Word) : Probability.CloseTo (mid a) (sim a) (failure p L) := by
    have hh := (session p I hc ct L hl (key a) (choices a) _ 0 (Probability.CloseTo.refl _)).bind_left advance
    simp only [zero_add,PMF.bind_bind] at hh
    simpa only [mid,sim,substituted,PMF.bind_map,Function.comp_def,hf,delivered] using hh
  have conn := (adaptive_loss mid sim _ stat i.sessions x).bind_left i.test.run
  let f := (forgeryCost L : ℝ)/2^p.secBits
  have hf0 : 0≤f := by dsimp [f];positivity
  have eq : ENNReal.ofReal ((i.sessions:ℝ)*f)=i.sessions*failure p L := by
    rw [ENNReal.ofReal_mul (by positivity)];simp [OTMaliciousSender.failure,f]
  rw [← eq] at conn
  have hh := Probability.CloseTo.abs_toReal_sub_le (by positivity : 0≤(i.sessions:ℝ)*f) conn {w | w=[true]}
  simpa only [Machine.acceptProb,Set.ofPred_eq_eq_singleton,PMF.toOuterMeasure_apply_singleton] using hh

end Foundations.OPRFDialogue
