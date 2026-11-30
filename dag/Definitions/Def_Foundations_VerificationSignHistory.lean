import Definitions.Def_Foundations_VerificationDenyTape

/-! # Forward a signing request and record its message and actual returned tag together -/
namespace Foundations.VerificationSignHistory
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open VerificationReplay (W Signed)
open VerificationDenyTape (pair history)
open RejectionForward (prepare staged ports)

def save (T L B : ℕ) : Prog 6 :=
  .prim (.copy 1 3) ⨾ .prim (.clear 4) ⨾ .prim (.copy 5 0) ⨾ frmN 4 5 T ⨾ frmN 4 3 L ⨾
  frmN 5 4 (2*T+2*L+2) ⨾ appendP 5 2 B ⨾ .prim (.copy 2 5) ⨾ .prim (.clear 5)

theorem flags (T L B : ℕ) : (save T L B).LoopFree ∧ (save T L B).CoinFree := by
  have a := cf_frmN (4:Fin 6) 5 T
  have b := cf_frmN (4:Fin 6) 3 L
  have c := cf_frmN (5:Fin 6) 4 (2*T+2*L+2)
  have d := coinFree_appendP (5:Fin 6) 2 B
  refine ⟨⟨trivial,trivial,trivial,lf_frmN ..,lf_frmN ..,lf_frmN ..,loopFree_appendP ..,trivial,trivial⟩,?_⟩
  simp only [CoinFree] at *
  simp [save,coinFreeB,a,b,c,d]

theorem store (T L B : ℕ) (q log t : W) (hq : q.length≤T) (hl : log.length≤B) (ht : t.length≤L) :
    (save T L B).run (Function.update (staged q log q L) 3 t)=
      Inline.layout (m:=3) q t (MultiTapeTM.frame (pair (q,t))++log) := by
  simp only [save,run_seq,run_prim]
  rw [run_frmN (o:=4) (a:=5) (by decide) T _ (by simpa [Prim.apply,staged,Inline.layout] using hq),
    run_frmN (o:=4) (a:=3) (by decide) L _ (by simpa [Prim.apply,staged,Inline.layout] using ht),
    run_frmN (o:=5) (a:=4) (by decide) (2*T+2*L+2) _ (by simp [Prim.apply,staged,Inline.layout,MultiTapeTM.length_frame];omega),
    run_appendP (by decide)]
  funext i
  fin_cases i <;> simp [staged,Inline.layout,Prim.apply,List.take_of_length_le hl,List.drop_eq_nil_of_le hl,
    pair,encodeTuple_cons,encodeTuple_nil]

def cap (T L B : ℕ) := 8*(T+L+B+1)
noncomputable def clock (T L B : ℕ) := (prepare T L).timeBoundT (fun _ => cap T L B) + queryTime T L +
  (save T L B).timeBoundT (fun _ => cap T L B)
noncomputable def handler (T L B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prepare T L)) 0 ports (.prog (save T L B)) (clock T L B)

theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (T L B : ℕ) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : (history s).length≤B) (ht : ∀ u,∀ z ∈ (O (0,q) u).support,z.1.length≤L) :
    Relay.FwdRuns O (handler T L B) (Inline.layout (m:=3) q [] (history s))
      (fun u => (O (0,q) u).map fun z => (Inline.layout q z.1 (history ((q,z.1)::s)),z.2)) := by
  let x := Inline.layout (m:=3) q [] (history s)
  let v := staged q (history s) q L
  have prep : (XProg.prog (prepare T L)).law x=PMF.pure v := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (RejectionForward.prep_cf ..),x,v,RejectionForward.run_prepare _ _ _ _ hq]
  have mid (z : Store 6) (h : z ∈ ((XProg.prog (prepare T L)).law x).support) : z=v := by simpa [prep] using h
  have h := fwdRuns_seq_query O (.prog (prepare T L)) (wf_of_lf _ (RejectionForward.prep_lf ..))
    (fun _ => cap T L B) 0 ports L T (fun _ => q) (.prog (save T L B)) (wf_of_lf _ (flags ..).1)
    (fun _ => cap T L B) x (by intro i;fin_cases i <;> simp [x,Inline.layout,cap] <;> omega)
    (by intro z hz;rw [mid z hz];exact ⟨rfl,hq,rfl,rfl⟩)
    (by intro z hz w hw i;rw [mid z hz];fin_cases i <;>
      simp [v,staged,ports,Inline.layout,tOut,MultiTapeTM.length_frame,cap] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [prep,PMF.pure_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _=PMF.pure ((save T L B).run (Function.update v 3 (z.1.take L)),z.2)
  rw [List.take_of_length_le (ht u z hz),store _ _ _ _ _ _ hq hs (ht u z hz)]
  rfl
end Foundations.VerificationSignHistory
