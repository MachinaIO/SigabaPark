import Definitions.Def_Foundations_SigChallengeIDNativeHost
import Definitions.Def_Foundations_RejectionCIPhase
import Definitions.Def_Foundations_RejectionBudget

/-! # Physical control ports for the authentication host

The private tape begins with the impersonation flag and two framed fields,
the public verification key and the saved forgery. The remaining tape word
belongs to the session manager. These ports fetch the ID input, return the
saved candidate, and switch phases without touching that session information.
-/
namespace Foundations.SigChallengeIDControlPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open MultiTapeTM (frame)
abbrev W := List Bool
def pack (phase : Bool) (vk saved rest : W) := phase :: (frame vk ++ frame saved ++ rest)
abbrev tapes (q a st : W) : Store 6 := Inline.layout (m:=3) q a st

def beginP : Prog 6 := .prim (.tail 2) ⨾ .prim (.cons 2 true)
def selectP (last : Bool) (pw : W) (B : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ rdN 4 3 5 (B+1) ⨾
  (if last then .prim (.clear 4) ⨾ rdN 1 3 5 (B+1)
   else NumberKit.emitW 1 (frame pw) ⨾ frmN 1 4 B) ⨾ .prim (.clear 3)

theorem begin_law (q vk saved rest : W) (phase : Bool) :
    beginP.run (tapes q [] (pack phase vk saved rest))=tapes q [] (pack true vk saved rest) := by
  funext i;fin_cases i <;> simp [beginP,run_seq,run_prim,Prim.apply,tapes,Inline.layout,pack]

theorem select_law (last : Bool) (pw : W) (B : ℕ) (q vk saved rest : W) (phase : Bool)
    (hv : vk.length≤B) (hs : saved.length≤B) :
    (selectP last pw B).run (tapes q [] (pack phase vk saved rest)) =
      tapes q (if last then saved else encodeTuple [pw,vk]) (pack phase vk saved rest) := by
  simp only [selectP,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=4) (x:=3) (d:=5) (by decide) (by decide) (by decide) vk (frame saved++rest) _ _
    (by simp [tapes,Inline.layout,pack,List.append_assoc]) (by simp [tapes,Inline.layout]) (by omega)]
  cases last
  · simp only [Bool.false_eq_true,ite_false,run_seq,NumberKit.run_emitW]
    rw [run_frmN (by decide) _ _ (by simpa [tapes,Inline.layout] using hv)]
    funext i;fin_cases i <;> simp [tapes,Inline.layout,encodeTuple_cons,encodeTuple_nil]
  · simp only [ite_true,run_seq,run_prim,Prim.apply]
    rw [run_rdN (o:=1) (x:=3) (d:=5) (by decide) (by decide) (by decide) saved rest _ _
      (by simp) (by simp [tapes,Inline.layout]) (by omega)]
    funext i;fin_cases i <;> simp [tapes,Inline.layout]

theorem shapes (last : Bool) (pw : W) (B : ℕ) :
    (selectP last pw B).LoopFree ∧ (selectP last pw B).CoinFree := by
  have a := cf_rdN (4:Fin 6) 3 5 (B+1)
  have b := cf_rdN (1:Fin 6) 3 5 (B+1)
  have c := cf_frmN (1:Fin 6) 4 B
  have d := NumberKit.coinFree_emitW (1:Fin 6) (frame pw)
  cases last <;> simp [selectP,LoopFree,lf_rdN,lf_frmN,DHM.lf_emitW,CoinFree,coinFreeB] at * <;> simp_all

noncomputable def port (ops : ℕ) (P : Prog 6) (B : ℕ) : Relay.FwdRoutine 6 ops :=
  fwdF (liftOps (ops':=ops) (XProg.prog P).compile) (RejectionForward.work P.pcount B)

theorem resource (ops : ℕ) (P : Prog 6) (lf : P.LoopFree) (B : ℕ) :
    (port ops P B).time=RejectionForward.work P.pcount B ∧ Fintype.card (port ops P B).State≤60*P.pcount := by
  refine ⟨rfl,?_⟩
  rw [port,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact DHM.size_le_of_loopFree lf

theorem realizes {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (P : Prog 6)
    (lf : P.LoopFree) (cf : P.CoinFree) (B : ℕ) (q st ans newSt : W) (hq : q.length≤B)
    (hs : st.length≤B) (eq : P.run (tapes q [] st)=tapes q ans newSt) :
    Relay.FwdRuns O (port ops P B) (tapes q [] st) (fun u => PMF.pure (tapes q ans newSt,u)) := by
  let v := tapes q [] st
  have fit : Fits v (fun _ => B) := by intro i;fin_cases i <;> simp_all [v,tapes,Inline.layout]
  have h := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => B))
  have cert := h.mono (show (XProg.prog P).timeBoundT (fun _ => B)≤RejectionForward.work P.pcount B from
    timeBoundT_le_pcount P lf _ (fun _ => le_refl B)) (P':=fun x => x=v) (fun _ e => e ▸ fit)
  have hh := fwdRuns_of_sruns O _ _ cert v rfl
  simpa only [port,XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ cf,v,eq,
    ProbComp.eval_pure,PMF.pure_map] using hh

theorem select_port {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (last : Bool)
    (pw : W) (B T : ℕ) (q vk saved rest : W) (phase : Bool) (hv : vk.length≤B) (hs : saved.length≤B)
    (hq : q.length≤T) (hp : (pack phase vk saved rest).length≤T) :
    Relay.FwdRuns O (port ops (selectP last pw B) T) (tapes q [] (pack phase vk saved rest))
      (fun u => PMF.pure (tapes q (if last then saved else encodeTuple [pw,vk]) (pack phase vk saved rest),u)) :=
  realizes O _ (shapes ..).1 (shapes ..).2 _ _ _ _ _ hq hp (select_law last pw B q vk saved rest phase hv hs)

open GlueP GGMHM

def setupP (skip B : ℕ) : Prog 6 :=
  .prim (.copy 3 0) ⨾ dropL 3 skip ⨾ NumberKit.emitW 2 [false] ⨾ appendP 2 3 B ⨾
    NumberKit.emitW 2 [false] ⨾ .prim (.clear 3)

theorem setup_shape (skip B : ℕ) : (setupP skip B).LoopFree ∧ (setupP skip B).CoinFree := by
  have d := cf_dropL (3:Fin 6) skip
  have v := NumberKit.coinFree_emitW (2:Fin 6) [false]
  have a := coinFree_appendP (2:Fin 6) 3 B
  refine ⟨⟨trivial,lf_dropL ..,DHM.lf_emitW ..,loopFree_appendP ..,DHM.lf_emitW ..,trivial⟩,?_⟩
  simp only [CoinFree] at *
  simp [setupP,coinFreeB, *]

theorem setup_count (skip B : ℕ) : (setupP skip B).pcount≤skip+2*B+12 := by
  simp [setupP,pcount,pcount_dropL,DHM.pcount_emitW,pcount_appendP]
  omega

theorem setup_law (params vk : W) (B : ℕ) (hv : (frame vk).length≤B) :
    let q := encodeTuple [params,vk]
    (setupP (frame params).length B).run (tapes q [] [])=tapes q [] (pack false vk [] []) := by
  intro q
  have suf : q.drop (frame params).length=frame vk := by simp [q,encodeTuple_cons,encodeTuple_nil]
  simp only [setupP,run_seq,run_prim,Prim.apply,run_dropL,NumberKit.run_emitW,run_appendP (by decide : (2:Fin 6)≠3)]
  have drop : q.drop (2*params.length+1)=frame vk := by simpa using suf
  funext i
  fin_cases i <;> simp [tapes,Inline.layout,pack,drop,List.take_of_length_le hv]
  all_goals rfl

theorem setup_port {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (params vk : W) (B T : ℕ) (hv : (frame vk).length≤B) (hq : (encodeTuple [params,vk]).length≤T) :
    let q := encodeTuple [params,vk]
    Relay.FwdRuns O (port ops (setupP (frame params).length B) T) (tapes q [] [])
      (fun u => PMF.pure (tapes q [] (pack false vk [] []),u)) := by
  intro q
  exact realizes O _ (setup_shape ..).1 (setup_shape ..).2 _ _ _ _ _ hq (by simp) (setup_law params vk B hv)

theorem begin_port {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (q vk saved rest : W) (phase : Bool) (T : ℕ) (hq : q.length≤T) (hp : (pack phase vk saved rest).length≤T) :
    Relay.FwdRuns O (port ops beginP T) (tapes q [] (pack phase vk saved rest))
      (fun u => PMF.pure (tapes q [] (pack true vk saved rest),u)) := by
  exact realizes O beginP ⟨trivial,trivial⟩ rfl _ _ _ _ _ hq hp (begin_law ..)

end Foundations.SigChallengeIDControlPorts
