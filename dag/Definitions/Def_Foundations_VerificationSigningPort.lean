import Definitions.Def_Foundations_VerificationSigningPacket

/-! One compiled signing call with persistent verification selection and full signing history. -/
namespace Foundations.VerificationSigningPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationDenyTape (history pair)
open VerificationSigningPacket
open MACChallengeIDLocalJournalTape (staged unpack pack)
open VerificationSigningGate (mid allowed)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)

theorem flags (p : MAC.Params) (T L C : ℕ) :
    (ask p T L C).LoopFree ∧ (ask p T L C).CoinFree ∧ (post T L C).LoopFree ∧ (post T L C).CoinFree := by
  have gg := VerificationSigningGate.flags p.msgLens T
  have a := cf_rdN (8:Fin 12) 2 9 (C+1)
  have b := coinFree_putW (5:Fin 12) (dummy p)
  have c := cf_frmN (4:Fin 12) 5 (room p T)
  have d := NumberKit.coinFree_emitW (4:Fin 12) (List.replicate L true)
  have f := cf_frmN (4:Fin 12) 5 T
  have g := cf_frmN (4:Fin 12) 3 L
  have h := cf_frmN (5:Fin 12) 4 (2*T+2*L+2)
  have j := coinFree_appendP (5:Fin 12) 2 C
  have k := cf_frmN (2:Fin 12) 8 C
  have m := coinFree_appendP (2:Fin 12) 9 C
  refine ⟨⟨lf_rdN ..,gg.1,⟨loopFree_putW ..,trivial⟩,lf_frmN ..,DHM.lf_emitW ..⟩,?_,
    ⟨⟨⟨trivial,trivial⟩,trivial,trivial,trivial,lf_frmN ..,lf_frmN ..,lf_frmN ..,loopFree_appendP ..,trivial,trivial⟩,
      trivial,trivial,trivial,lf_frmN ..,loopFree_appendP ..⟩,?_⟩ <;>
    simp only [CoinFree] at * <;> simp_all [ask,unpack,post,store,pack,CoinFree,coinFreeB]

def pins : Fin 3 ↪ Fin 12 := ⟨fun i => ⟨i.val+3,by omega⟩,by intro a b e;apply Fin.ext;have := congrArg Fin.val e;dsimp at this;omega⟩
def cap (p : MAC.Params) (T L C D : ℕ) := 8*(room p T+T+L+C+D+1)
noncomputable def clock (p : MAC.Params) (T L C D : ℕ) :=
  (ask p T L C).timeBoundT (fun _ => cap p T L C D)+queryTime (room p T) L+
    (post T L C).timeBoundT (fun _ => cap p T L C D)
noncomputable def routine (p : MAC.Params) (T L C D : ℕ) : Relay.FwdRoutine 12 1 :=
  seqQ (.prog (ask p T L C)) 0 pins (.prog (post T L C)) (clock p T L C D)

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T L C D : ℕ)
    (q log : W) (v : Cursor) (hq : q.length≤T) (hl : log.length≤C) (hv : (wire v).length≤C)
    (hn : (wire (VerificationCapture.step v true q)).length≤C) (hd : (frame (wire v)++log).length≤D)
    (size : ∀ u,∀ z∈(O (0,dest p q v) u).support,z.1.length≤L)
    (fits : ∀ u,∀ z∈(O (0,dest p q v) u).support,(next p q z.1 log v).length≤C) :
    Relay.FwdRuns O (routine p T L C D) (outer q [] (frame (wire v)++log))
      (fun u => (O (0,dest p q v) u).map fun z =>
        (outer q (reply p q z.1 v) (frame (wire (VerificationCapture.step v true q))++next p q z.1 log v),z.2)) := by
  let x := outer q [] (frame (wire v)++log)
  let y := pending p q log v L
  have f := flags p T L C
  have prep' : (XProg.prog (ask p T L C)).law x=PMF.pure y := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ f.2.1,x,y,prep p T L C q log v hq hv]
  have mid' (z : Store 12) (hz : z∈((XProg.prog (ask p T L C)).law x).support) : z=y := by simpa [prep'] using hz
  have len : (dest p q v).length≤room p T := by unfold dest room;split <;> omega
  have small : (allowed p q v).length≤1 := by
    cases v with
    | closed => simp [allowed]
    | live i => cases i <;> simp [allowed,VerificationSigningGate.mark];split <;> simp
  have r := fwdRuns_seq_query O (.prog (ask p T L C)) (wf_of_lf _ f.1)
    (fun _ => cap p T L C D) 0 pins L (room p T) (fun _ => dest p q v)
    (.prog (post T L C)) (wf_of_lf _ f.2.2.1) (fun _ => cap p T L C D) x
    (by intro i;fin_cases i <;> simp [x,outer,Inline.layout,cap] <;> omega)
    (by intro z hz;rw [mid' z hz];exact ⟨rfl,len,rfl,rfl⟩)
    (by intro z hz t ht i;rw [mid' z hz,show pins tOut=(3:Fin 12) from rfl];fin_cases i <;> simp [y,pending,mid,staged,outer,Inline.layout,cap] <;> omega)
  convert r using 1 <;> try rfl
  funext u
  rw [prep',PMF.pure_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ f.2.2.2,ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _=PMF.pure ((post T L C).run (Function.update y 3 (z.1.take L)),z.2)
  rw [List.take_of_length_le (size u z hz),save p T L C q z.1 log v hq (size u z hz) hl (fits u z hz) hn]
end Foundations.VerificationSigningPort
