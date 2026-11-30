import Definitions.Def_Foundations_NMAC_ForwardRequest
import Definitions.Def_Foundations_Yao_HandlerLocal

/-! # Forwarding a prepared request and installing the bounded host reply -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.MRoutine Foundations.EtMR Foundations.GGMRoutine

def readRequest : List Bool → List Bool
  | true :: b :: rest => b :: readRequest rest
  | _ => []

theorem read_request (x : List Bool) (T : ℕ) : readRequest (ComparePhase.request x T) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

def pins : Fin 3 ↪ Fin 42 := ⟨![3,1,4],by decide⟩

def port (M : Machine) := pins.trans (eW M)

def install : Prog 42 := .prim (.copy 1 3) ⨾ .prim (.clear 3)

def tailTime (H T E : ℕ) := queryTime H T + timeBoundT install (fun _ => 2*H+T+E+2)

noncomputable def tailPhase (M : Machine) :=
  (queryPhase (0 : Fin 1) (port M)).seq (liftOps (ops' := 1) (viewPhase M install))

noncomputable def tailLaw (M : Machine) (T : ℕ) (s : Store (nT M)) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store (nT M)) :=
  (fun w => G M (s 0) (lv (w.take T) (s (eW M 2)))) <$>
    ProbOracleComp.query (0,readRequest (s (eW M 1)))

theorem runs_tail (M : Machine) (H T E : ℕ) :
    SRuns (tailPhase M) (tailTime H T E)
      (fun s => ∃ q x es, x.length ≤ H ∧ es.length ≤ E ∧
        s = G M q (lv (ComparePhase.request x T) es)) (tailLaw M T) := by
  intro s hs
  obtain ⟨q,x,es,hx,he,rfl⟩ := hs
  let v := lv (ComparePhase.request x T) es
  let s₀ := G M q v
  let C := 2*H+T+E+2
  let f := fun w : List Bool => Function.update s₀ (eW M 3) (w.take T)
  have h₁ : SRuns (queryPhase (0 : Fin 1) (port M)) (queryTime H T) (fun s => s = s₀)
      (fun _ => f <$> ProbOracleComp.query (0,x)) :=
    sruns_congr ((srunsQuery (0 : Fin 1) (port M) T H (fun _ => x)).mono (P' := fun s => s = s₀) le_rfl (by
      rintro s rfl
      exact ⟨by change G M q v (eW M 1) = _; rw [G_eW]; rfl,hx,
        by change G M q v (eW M 3) = _; rw [G_eW]; rfl,
        by change G M q v (eW M 4) = _; rw [G_eW]; rfl⟩)) (by rintro _ rfl; intros; rfl)
  have hlift := (srunsView M install (ElGamalM.wf_of_lf _ (show install.LoopFree from ⟨trivial,trivial⟩))
      (fun _ => C)).lift (ops' := 1)
  have h₂ := hlift.mono le_rfl (P' := fun s => ∃ w, s = f w) (by
    rintro s ⟨w,rfl⟩
    have ht := List.length_take_le T w
    intro i
    simp only [f,s₀,update_G,G_eW,Function.update_apply,v,lv]
    split_ifs <;> simp [C,ComparePhase.request,length_frame] <;> omega)
  have hh := h₁.seq h₂ (by
    intro s hs v hv
    obtain ⟨w,_,rfl⟩ := supp_map hv
    exact ⟨w,rfl⟩)
  apply sruns_congr hh _ s₀ rfl
  rintro _ rfl σ O u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    PMF.bind_map,tailLaw,s₀,G_zero,G_eW,v,lv,ite_true,read_request]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext z
  simp only [Function.comp_apply,Prod.map,ProbOracleComp.runWith_sample,ProbComp.eval_map,
    denote_eq_run_of_coinFree install (by rfl),ProbComp.eval_pure,PMF.pure_map,f,s₀,update_G,
    G_comp,embedF_G]
  congr 3
  funext i
  by_cases h : i = 1 <;> by_cases h' : i = 3 <;>
    simp [install,run_seq,run_prim,Prim.apply,v,lv,Function.update_apply,h,h']

end Foundations.NMAC.Forward
