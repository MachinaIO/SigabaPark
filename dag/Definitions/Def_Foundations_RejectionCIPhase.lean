import Definitions.Def_Foundations_RejectionTape

/-! Theorem 9.1, pp. 363–365. The private phase tape stores either a unary
countdown to the selected decryption query or the exact frozen ciphertext.
A distinct tag preserves the distinction between a frozen empty word and a
pending guess. Both operations are fixed tape programs. -/
namespace Foundations.RejectionCIPhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine

abbrev Phase := ℕ ⊕ List Bool

def word : Phase → List Bool
  | .inl j => false :: List.replicate j true
  | .inr c => true :: c

def advance (q : List Bool) : Phase → Phase
  | .inl 0 => .inr q
  | .inl (j+1) => .inl j
  | .inr c => .inr c

def output : Phase → List Bool
  | .inr c => c
  | .inl _ => []

def tick : Prog 6 :=
  .ifBit 2 (Prog.nop 1)
    (.prim (.tail 2) ⨾ .ifBlank 2
      (.prim (.copy 2 0) ⨾ .prim (.cons 2 true))
      (.prim (.tail 2) ⨾ .prim (.cons 2 false)))

def readout : Prog 6 :=
  .ifBit 2 (.prim (.copy 1 2) ⨾ .prim (.tail 1)) (Prog.nop 1)

theorem tick_run (q : List Bool) (s : Phase) :
    tick.run (Inline.layout (m := 3) q [] (word s)) =
      Inline.layout q [] (word (advance q s)) := by
  rcases s with j | c
  · cases j <;> funext i <;> fin_cases i <;>
      simp [tick,word,advance,List.replicate_succ,Inline.layout,Prog.nop,Prim.apply,hd,run_ifBit,run_seq,run_ifBlank,run_prim]
  · funext i; fin_cases i <;> simp [tick,word,advance,Inline.layout,Prog.nop,Prim.apply,hd,run_ifBit,run_seq,run_ifBlank,run_prim]

theorem readout_run (q : List Bool) (s : Phase) :
    readout.run (Inline.layout (m := 3) q [] (word s)) =
      Inline.layout q (output s) (word s) := by
  cases s <;> funext i <;> fin_cases i <;>
    simp [readout,word,output,Inline.layout,Prog.nop,Prim.apply,hd,run_ifBit,run_seq,run_ifBlank,run_prim]

def program (final : Bool) := if final then readout else tick

def clock (B : ℕ) := 10 * (2*(B+10)+5)

noncomputable def routine (ops : ℕ) (final : Bool) (B : ℕ) : Relay.FwdRoutine 6 ops :=
  fwdF (liftOps (ops' := ops) (XProg.prog (program final)).compile) (clock B)

theorem realizes {ops : ℕ} {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (final : Bool) (B : ℕ) (q : List Bool) (s : Phase)
    (hq : q.length ≤ B) (hs : (word s).length ≤ B) :
    Relay.FwdRuns O (routine ops final B) (Inline.layout (m := 3) q [] (word s))
      (fun u => PMF.pure (Inline.layout q (if final then output s else [])
        (word (if final then s else advance q s)),u)) := by
  let P := program final
  let v := Inline.layout (m := 3) q [] (word s)
  have lf : P.LoopFree := by cases final <;> simp [P,program,tick,readout,Prog.nop,LoopFree]
  have cf : P.CoinFree := by cases final <;> rfl
  have count : P.pcount ≤ 10 := by cases final <;> decide
  have fits : Fits v (fun _ => B) := by intro i; fin_cases i <;> simp_all [v,Inline.layout]
  have ht := timeBoundT_le_pcount P lf (fun _ => B) (fun _ => le_refl B)
  have h := SRuns.lift (ops' := ops) (srunsProg (.prog P) (ElGamalM.wf_of_lf _ lf) (fun _ => B))
  have h' := fwdRuns_of_sruns O _ _ (h.mono
    (show XProg.timeBoundT (.prog P) (fun _ => B) ≤ clock B from
     ht.trans (Nat.mul_le_mul count (by omega))) (P' := fun x => x = v) (fun _ e => e ▸ fits)) v rfl
  have runP : P.run v = Inline.layout q (if final then output s else []) (word (if final then s else advance q s)) := by
    cases final <;> first | exact tick_run .. | exact readout_run ..
  change Relay.FwdRuns O _ v _
  convert h' using 1 <;> try rfl
  funext u
  simp only [XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ cf,
    ProbComp.eval_pure,PMF.pure_map,runP]

end Foundations.RejectionCIPhase
