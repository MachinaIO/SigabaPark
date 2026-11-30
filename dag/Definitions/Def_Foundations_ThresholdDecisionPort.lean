import Definitions.Def_Foundations_ThresholdPublicKeyPort

/-! # Decryption decision forwarding for fresh, aborted and active sessions -/
namespace Foundations.ThresholdDecisionPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MRoutine Cslib ElGamalM GGMHM
open GenericThresholdSig (Word)
open ThresholdSetupPacket (table)

def program : Prog 42 :=
  .ifBlank 2 (Prog.nop 0) (.ifBit 2 (Prog.nop 0)
    (.prim (.snoc 3 true) ⨾ .prim (.eq 0 3 1) ⨾ .prim (.clear 3)))

def answer (q st : Word) : Word :=
  match st with
  | false :: _ => [decide (q=[true])]
  | _ => []

theorem denote_run (q st : Word) : run program (table q [] st) = table q (answer q st) st := by
  cases st with
  | nil => simp [program,run_ifBlank,run_nop,table,Inline.layout,answer]
  | cons b st =>
    cases b <;> simp [program,run_ifBlank,run_ifBit,run_seq,run_prim,run_nop,Prim.apply,hd,table,Inline.layout,answer]
    funext i
    fin_cases i <;> simp [Function.update_apply, Inline.layout]

theorem accepts (q st : Word) :
    answer q st=[true] ↔ q=[true] ∧ ∃ rest,st=false::rest := by
  cases st with
  | nil => simp [answer]
  | cons b st => cases b <;> simp [answer]

noncomputable def routine (ops V : ℕ) :=
  fwdF (liftOps (ops':=ops) (XProg.prog program).compile) (RejectionForward.work 7 V)

theorem resources (ops V : ℕ) : (routine ops V).time=RejectionForward.work 7 V ∧
    Fintype.card (routine ops V).State≤420 := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (p:=program) (by simp [program,LoopFree,Prog.nop])).trans (by decide)

theorem runs {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word) (q st : Word)
    (V : ℕ) (hq : q.length≤V) (hs : st.length≤V) :
    Relay.FwdRuns O (routine ops V) (table q [] st)
      (fun u => PMF.pure (table q (answer q st) st,u)) := by
  let s := table q [] st
  have fit : Fits s (fun _ => V) := by intro i;simp only [s,table,Inline.layout];split_ifs <;> simp_all
  have lf : program.LoopFree := by simp [program,LoopFree,Prog.nop]
  have cf : program.CoinFree := by rfl
  have ht := timeBoundT_le_pcount program lf (fun _ => V) (fun _ => le_refl V)
  have clock : program.timeBoundT (fun _ => V) ≤ RejectionForward.work 7 V := by
    have hn : program.pcount ≤ 7 := by decide
    apply ht.trans (Nat.mul_le_mul hn _);omega
  have localRun := SRuns.lift (ops':=ops) (srunsProg (.prog program) (wf_of_lf _ lf) (fun _ => V))
  have cert := localRun.mono (show (XProg.prog program).timeBoundT (fun _ => V) ≤ _ from clock)
    (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have den : program.denote s = pure (table q (answer q st) st) := by
    rw [denote_eq_run_of_coinFree program cf]
    exact congrArg pure (denote_run q st)
  simpa only [routine,ProbOracleComp.runWith_sample,XProg.denote,den,ProbComp.eval_pure,PMF.pure_map]
    using fwdRuns_of_sruns O _ _ cert s rfl

end Foundations.ThresholdDecisionPort
