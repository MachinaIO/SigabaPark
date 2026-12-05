import Definitions.Def_Foundations_ThresholdSetupPacket
import Definitions.Def_Foundations_RejectionBudget

/-! # A compiled setup forwarding routine for either base challenger -/
namespace Foundations.ThresholdSetupPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM GlueP EtMR GGMHM
open GenericThresholdSig (Word)
open GenericThresholdSig.IndexScan (indices scan)
open ThresholdSetupPacket (table fresh installed outcome)
open ThresholdSubsetTape (registers marks)

def program (n t B j : ℕ) (keys : ℕ → Word) : Prog 42 :=
  .ifBit 2 (.prim (.copy 20 0) ⨾ ThresholdSubsetTape.code j keys (indices n) ⨾ ThresholdSetupPacket.finish B t)
    (Prog.nop 0)

def reply (n t j : ℕ) (keys : ℕ → Word) (q pk : Word) :=
  let z := scan (indices n) q
  outcome q pk z.2 z.1.length t (encodeTuple (z.1.map keys)) (marks j z.1)

theorem shape (n t B j : ℕ) (keys : ℕ → Word) :
    (program n t B j keys).LoopFree ∧ (program n t B j keys).CoinFree := by
  have sh := ThresholdSubsetTape.shape j keys (indices n)
  have l := coinFree_putW (30:Fin 42) (unary t)
  have a := cf_frmL 2 B [3,4]
  have b := cf_frmL 1 B [5,6,26]
  have c := cf_clrs [20,21,26,27,30,31]
  constructor
  · simp [program,ThresholdSetupPacket.finish,ThresholdSetupPacket.installP,ThresholdSetupPacket.cleanup,
      LoopFree,Prog.nop,sh.1,lf_frmL,lf_clrs,loopFree_putW]
  · have sc := sh.2
    simp only [CoinFree] at *
    simp [program,ThresholdSetupPacket.finish,ThresholdSetupPacket.installP,ThresholdSetupPacket.cleanup,
      coinFreeB,Prog.nop, *]

theorem compiled_reply (n t B j : ℕ) (keys : ℕ → Word) (q pk : Word) (hq : q.length≤B) (hp : pk.length≤B)
    (hsize : (encodeTuple ((scan (indices n) q).1.map keys)).length≤B) :
    run (program n t B j keys) (table q [] (fresh pk)) =
      table q (reply n t j keys q pk).1 (reply n t j keys q pk).2 := by
  let s := table q [] (fresh pk)
  have initial : Function.update s 20 q = registers s q 0 [] [] := by
    funext i
    by_cases i=20 <;> by_cases i=21 <;> by_cases i=26 <;> by_cases i=27 <;>
      simp_all [s,table,Inline.layout,registers,GenericThresholdSig.IndexScan.state,Function.update_apply,unary]
  have clean : ∀ a ∈ ([22,23,24,25] : List (Fin 42)),s a=[] := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rfl
  rw [program,run_ifBit,if_pos (by rfl),run_seq,run_prim]
  change run _ (Function.update s 20 q) = _
  rw [initial,run_seq,ThresholdSubsetTape.code_run s clean]
  simp only [Nat.zero_add,List.nil_append,reply]
  apply ThresholdSetupPacket.finish_run _ _ _ _ _ _ _ _ hq hp hsize

theorem closed_session (n t B j : ℕ) (keys : ℕ → Word) (q st : Word) (closed : hd st=false) :
    run (program n t B j keys) (table q [] st) = table q [] st := by
  simp [program,run_ifBit,table,Inline.layout,closed,run_nop]

theorem count (n t B j : ℕ) (keys : ℕ → Word) (hb : ∀ i ∈ indices n,(keys i).length≤B) :
    (program n t B j keys).pcount ≤ n*(10*n+2*B+48)+60*(B+t+1)+50 := by
  have sc := ThresholdSubsetTape.count n B j keys (indices n)
    (fun i hi => ⟨(Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 n by simpa [indices] using hi)).2,hb i hi⟩)
  rw [show (indices n).length=n by simp [indices]] at sc
  simp [program,ThresholdSetupPacket.finish,ThresholdSetupPacket.installP,ThresholdSetupPacket.cleanup,
    pcount,Prog.nop,pcount_frmL,pcount_putW,pcount_clrs,unary] <;> omega

def budget (n t B : ℕ) := n*(10*n+2*B+48)+60*(B+t+1)+50

noncomputable def routine (ops n t B j : ℕ) (keys : ℕ → Word) :=
  fwdF (liftOps (ops':=ops) (XProg.prog (program n t B j keys)).compile) (RejectionForward.work (budget n t B) (B+1))

theorem resources (ops n t B j : ℕ) (keys : ℕ → Word) (hb : ∀ i ∈ indices n,(keys i).length≤B) :
    (routine ops n t B j keys).time = RejectionForward.work (budget n t B) (B+1) ∧
    Fintype.card (routine ops n t B j keys).State ≤ 60*budget n t B := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (shape n t B j keys).1).trans (Nat.mul_le_mul_left _ (count n t B j keys hb))

theorem forwards {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (n t B j : ℕ) (keys : ℕ → Word) (hb : ∀ i ∈ indices n,(keys i).length≤B)
    (q pk : Word) (hq : q.length≤B) (hp : pk.length≤B)
    (hsize : (encodeTuple ((scan (indices n) q).1.map keys)).length≤B) :
    Relay.FwdRuns O (routine ops n t B j keys) (table q [] (fresh pk))
      (fun u => PMF.pure (table q (reply n t j keys q pk).1 (reply n t j keys q pk).2,u)) := by
  let P := program n t B j keys
  let v := table q [] (fresh pk)
  have fit : Fits v (fun _ => B+1) := by
    intro i; simp only [v,table,Inline.layout];split_ifs <;> simp_all [fresh] <;> omega
  obtain ⟨lf,cf⟩ := shape n t B j keys
  have ht := timeBoundT_le_pcount P lf (fun _ => B+1) (fun _ => le_refl _)
  have cnt : P.pcount≤budget n t B := count n t B j keys hb
  have bound : P.timeBoundT (fun _ => B+1) ≤ RejectionForward.work (budget n t B) (B+1) :=
    ht.trans (Nat.mul_le_mul cnt (by omega))
  have h := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => B+1))
  have h' := h.mono (show (XProg.prog P).timeBoundT (fun _ => B+1) ≤ _ from bound)
    (P':=fun s => s=v) (fun _ e => e ▸ fit)
  simpa [routine,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ cf,P,v,compiled_reply _ _ _ _ _ _ _ hq hp hsize,
    ProbOracleComp.runWith_sample] using fwdRuns_of_sruns O _ _ h' v rfl

end Foundations.ThresholdSetupPort
