import Definitions.Def_Foundations_RejectionCIForward

/-! Final and unused internal channels of the CI wrapper for Theorem 9.1.
The final routine reads at most T bits of the saved candidate and leaves
the phase tape intact; the unused channel always answers the empty word. -/
namespace Foundations.RejectionCIFinal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionCIPhase

def back (T : ℕ) : Prog 6 :=
  .prim (.copy 3 1) ⨾ .prim (.clear 1) ⨾ appendP 1 3 T ⨾ .prim (.clear 3)

def program (last : Bool) (T : ℕ) : Prog 6 :=
  if last then readout ⨾ back T else Prog.nop 1

theorem law (last : Bool) (T : ℕ) (q : List Bool) (s : Phase) :
    (program last T).run (Inline.layout (m := 3) q [] (word s)) =
      Inline.layout q (if last then (output s).take T else []) (word s) := by
  cases last
  · simp [program,run_nop]
  · simp only [program,ite_true,run_seq,readout_run,back,run_prim]
    rw [run_appendP (by decide)]
    funext i; fin_cases i <;> simp [Prim.apply,Inline.layout]

theorem lf (last : Bool) (T : ℕ) : (program last T).LoopFree := by
  cases last <;> simp [program,readout,back,Prog.nop,LoopFree,loopFree_appendP]

theorem cf (last : Bool) (T : ℕ) : (program last T).CoinFree := by
  have h := coinFree_appendP (1:Fin 6) 3 T
  cases last <;> simp_all [program,readout,back,Prog.nop,CoinFree,coinFreeB]

theorem count (last : Bool) (T : ℕ) : (program last T).pcount ≤ 2*T+10 := by
  cases last <;> simp [program,readout,back,Prog.nop,pcount] <;> omega

def clock (T B : ℕ) := RejectionForward.work (2*T+10) B

noncomputable def routine (last : Bool) (T B : ℕ) : Relay.FwdRoutine 6 2 :=
  fwdF (liftOps (ops' := 2) (XProg.prog (program last T)).compile) (clock T B)

theorem realizes {σ : Type} (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (last : Bool) (T B : ℕ) (q : List Bool) (s : Phase)
    (hq : q.length ≤ B) (hs : (word s).length ≤ B) :
    Relay.FwdRuns O (routine last T B) (Inline.layout (m := 3) q [] (word s))
      (fun u => PMF.pure (Inline.layout q (if last then (output s).take T else []) (word s),u)) := by
  let P := program last T
  let v := Inline.layout (m := 3) q [] (word s)
  have fits : Fits v (fun _ => B) := by intro i; fin_cases i <;> simp_all [v,Inline.layout]
  have ht := timeBoundT_le_pcount P (lf ..) (fun _ => B) (fun _ => le_refl B)
  have h := SRuns.lift (ops' := 2) (srunsProg (.prog P) (wf_of_lf _ (lf ..)) (fun _ => B))
  have hc : P.pcount ≤ 2*T+10 := count ..
  have h' := fwdRuns_of_sruns O _ _ (h.mono
    (show XProg.timeBoundT (.prog P) (fun _ => B) ≤ clock T B from
     ht.trans (Nat.mul_le_mul hc (by omega))) (P' := fun x => x = v) (fun _ e => e ▸ fits)) v rfl
  simpa [routine,v,P,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (cf ..),law,
    ProbOracleComp.runWith_sample] using h'

theorem states (last : Bool) (T B : ℕ) : Fintype.card (routine last T B).State ≤ 60*(2*T+10) := by
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (lf last T)).trans (Nat.mul_le_mul_left _ (count last T))

end Foundations.RejectionCIFinal
