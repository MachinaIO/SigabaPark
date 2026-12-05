import Definitions.Def_Foundations_NMAC_CompareFormat
import Definitions.Def_Foundations_NMAC_PairPrep

/-! # The bounded two-query comparison driver on the selected pair word -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM
open Foundations.MRoutine Foundations.GGMHM Foundations.ElGamalM

noncomputable def progHost (P : Prog 8) := liftOps (ops' := 1) P.compile

theorem runs_progHost (P : Prog 8) (hf : P.WF) (hc : P.CoinFree) (s : Store 8)
    (x out : List Bool) (N : ℕ) (hN : maxLen s ≤ N) :
    (progHost P).RunsWords x s out (timeBound P N) (pure ()) (fun _ => run P s) (fun _ => []) := by
  have h := compile_runsWordsU P hf hc x N s out hN
  rw [← ProbOracleComp.sample_pure] at h ⊢
  exact runsWords_liftOps _ h

def rejectP : Prog 8 := .prim (.cons 0 false)
noncomputable def reject := (progHost rejectP).seq
  (MultiTapePTM.ofDeterministic (emitTM (0 : Fin 8)) : MultiTapePTM 8 Bool Bool (Fin 1))
noncomputable def valid (B lim : ℕ) := (progHost (formatP B lim)).seq (driver left right 0)
noncomputable def post (B lim : ℕ) := MultiTapePTM.branch 0 (valid B lim) reject

def postTime (B lim : ℕ) :=
  timeBound (formatP B lim) (4*B+2) + (queryTime B lim + queryTime B lim + (2*((2*B+1+lim)+1)+3+4)) + 20

def finalStore (q r : List Bool) (lim : ℕ) (ab : List Bool × List Bool) :=
  result (stored (ready q r lim) left right ab) (left tOut) (right tOut) 0

theorem runs_valid (B lim : ℕ) (q r : List Bool) (hq : q.length ≤ B) (hr : r.length ≤ B)
    (x out : List Bool) :
    (post B lim).RunsWords x (inputStore 0 (encodeTuple [q,r])) out (postTime B lim)
      (replies q r lim) (finalStore q r lim) (fun ab => [decide (ab.1 = ab.2)]) := by
  have hh := runs_progHost (formatP B lim) (wf_of_lf _ (format_lf ..)) (format_cf ..)
    (inputStore 0 (encodeTuple [q,r])) x out (4*B+2) ((maxLen_inputStore ..).trans
      (by rw [PRFMAC.length_two]; omega))
  rw [run_formatP _ _ _ _ hq hr] at hh
  have hc := runs_driver left right (by decide) 0 q r lim B (2*B+1+lim) hq hr (ready q r lim) (max_ready B lim q r hq hr)
    (Nat.le_add_left ..) (by simp [ready,left,tIn,Function.update_apply])
    (by simp [ready,right,tIn,Function.update_apply]) (by simp [ready,left,tOut,Function.update_apply])
    (by simp [ready,left,Function.update_apply]) (by simp [ready,right,tOut,Function.update_apply])
    (by simp [ready,right,Function.update_apply]) x (out ++ [])
  apply (MultiTapePTM.RunsWords.branch_ne_nil 0 reject _ (hh.seq_pure_left hc)).mono
  · unfold postTime; omega
  · simp [inputStore,encodeTuple_cons,MultiTapeTM.frame]

theorem runs_empty (B lim : ℕ) (x out : List Bool) :
    (post B lim).RunsWords x (inputStore 0 []) out (postTime B lim) (pure ())
      (fun _ => run rejectP (inputStore 0 [])) (fun _ => [false]) := by
  let s := inputStore (0 : Fin 8) []
  have h := runs_progHost rejectP trivial rfl s x out 0 (maxLen_inputStore ..)
  have he := runs_emit 0 x (out ++ []) (run rejectP s)
  have hv : run rejectP s 0 = [false] := by simp [s,rejectP,run_prim,Prim.apply,inputStore]
  rw [hv] at he
  apply (MultiTapePTM.RunsWords.branch_nil 0 (valid B lim) (by simp [s,inputStore]) (h.seq_pure_left he)).mono
  unfold postTime
  change  _ ≤ _ + 20
  apply Nat.le_add_left_of_le
  decide

end Foundations.NMAC.ComparePhase
