import Definitions.Def_Foundations_SchnorrIDC_SimZero

/-! # Local transcript queries of the generic identification relay

The private tape stores the impersonation flag followed by the public input.
A transcript query runs the supplied simulator on this input. The answer
tape receives the simulator's entire output before impersonation, and the
empty string afterwards, with the private tape preserved in both cases. -/
namespace Foundations.IDRelayLocal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM ElGamalM.ElG EtMM EtMR SchnorrIDR

def prepare : Prog 42 := .prim (.copy 40 2) ⨾ .prim (.tail 40)
def finish : Prog 42 := .ifBit 2 (.prim (.clear 1)) (.prim (.copy 1 41)) ⨾ keepP [1,2]
def ready (st : List Bool) := Function.update (lv [] st) 40 st.tail

theorem prep (st : List Bool) : run prepare (lv [] st)=ready st := by
  funext j; by_cases h : j=40 <;> simp [prepare,run_seq,run_prim,Prim.apply,ready,lv,Function.update_apply,h]
theorem done_view (st a : List Bool) :
    run finish (Function.update (ready st) 41 a) = lv (if hd st then [] else a) st := by
  funext j
  simp only [finish,run_seq,run_keepP,run_ifBit]
  by_cases h : hd st=true <;> by_cases h₁ : j=1 <;> by_cases h₂ : j=2 <;>
    simp (config:={decide:=true}) [ready,lv,Function.update_apply,run_prim,Prim.apply,h,h₁,h₂]

theorem lf_finish : finish.LoopFree := ⟨⟨trivial,trivial⟩,lf_keepP _⟩
theorem cf_finish : finish.CoinFree := by
  have h := cf_keepP [1,2];simpa [finish,CoinFree,coinFreeB] using h

noncomputable def preM (M : Machine) := liftOps (ops':=3) (viewPhase M prepare)
noncomputable def postM (M : Machine) := liftOps (ops':=3) (viewPhase M finish)
noncomputable def main (M : Machine) := ((preM M).seq (zM M)).seq (postM M)
noncomputable def clock (M : Machine) (B : ℕ) :=
  timeBoundT prepare (ℓB B)+machTime M+timeBoundT finish (ℓB B)
noncomputable def routine (M : Machine) (B : ℕ) := fwdF (main M) (clock M B)

theorem law {τ : Type} (O : Fin 3 × List Bool → StateT τ PMF (List Bool))
    (M : Machine) (B : ℕ) (b st : List Bool) (hs : st.length≤B) (hm : M.time≤B) :
    Relay.FwdRuns O (routine M B) (Inline.layout b [] st)
      (fun t => (M.run st.tail).map (fun a => (Inline.layout b (if hd st then [] else a) st,t))) := by
  let V := ready st
  let R := fun a : List Bool => Function.update V 41 a
  have hf : Fits V (ℓB B) := fits_upd (fits_lv (by simp) hs) 40 (by simp [ℓB];omega)
  have p := ((srunsView M prepare (wf_of_lf _ (show prepare.LoopFree from ⟨trivial,trivial⟩)) (ℓB B)).lift
    (ops':=3)).mono le_rfl (P':=fun s => s=G M b (lv [] st)) (by
      rintro _ rfl;rw [G_comp];exact fits_lv (by simp) hs)
  have m := ((srunsMach M (eB M)).lift (ops':=3)).mono le_rfl (P':=fun s => s=G M b V) (by
    rintro _ rfl j hj
    by_cases ho : j=outW M
    · subst j;rw [eB_outW,G_eW];simp [V,ready,lv]
    · exact G_big _ _ _ (by rw [eB_other _ j hj ho];omega))
  have post := ((srunsView M finish (wf_of_lf _ lf_finish) (ℓB B)).lift (ops':=3)).mono le_rfl
    (P':=fun s => ∃ a : List Bool,a.length≤M.time ∧ s=G M b (R a)) (by
      rintro _ ⟨a,ha,rfl⟩;rw [G_comp];exact fits_upd hf 41 (ha.trans hm))
  have pm := p.seq m (by
    rintro _ rfl z hz
    have h := supp_sample hz
    rw [eval_viewCF _ (show prepare.CoinFree from rfl),prep,PMF.mem_support_pure_iff] at h
    exact h)
  have all := pm.seq post (by
    rintro _ rfl z hz
    obtain ⟨v,hv,hr⟩ := supp_bind hz
    have hv' := supp_sample hv
    rw [eval_viewCF _ (show prepare.CoinFree from rfl),prep,PMF.mem_support_pure_iff] at hv'
    subst v
    have hh := supp_sample hr
    rw [ProbComp.eval_map,PMF.mem_support_map_iff] at hh
    obtain ⟨a,ha,rfl⟩ := hh
    rw [eB_outW,update_G]
    exact ⟨a,length_le_time_of_mem M _ _ ha,rfl⟩)
  have H := fwdRuns_of_sruns O _ (clock M B) all _ rfl
  simp only [layout_G]
  refine (congrArg (Relay.FwdRuns O (routine M B) (G M b (lv [] st))) ?_).mp H
  funext t
  rw [bind_assoc,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    eval_viewCF _ (show prepare.CoinFree from rfl),prep,PMF.pure_map,PMF.pure_bind]
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_map,
    PMF.map_comp,PMF.bind_map]
  simp only [Function.comp_apply,eB_inW,G_eW]
  change ((M.run st.tail).bind _) = _
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  simp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_sample,eB_outW,update_G,eval_viewCF _ cf_finish,done_view,PMF.pure_map]

end Foundations.IDRelayLocal
