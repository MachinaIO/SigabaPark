import Definitions.Def_Foundations_GuardedSilentGame

/-! Terminal handling for the two prefix-free experiments on the shared journal tapes. -/
namespace Foundations.GuardedExitPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open GuardedStateRelay (W)
def program (m : ℕ) (active b : Bool) : Prog (m+3) :=
  if active then .ifBlank 2 (.prim (.cons 1 b)) (.prim (.cons 1 true) ⨾ .prim (.eq 0 1 1)) else Prog.nop 1
def value (active b : Bool) (q log : W) : W := if active then (if log=[] then [b] else [MAC.Accepts q]) else []
theorem law (m : ℕ) (active b : Bool) (q log : W) :
    (program m active b).run (Inline.layout q [] log)=Inline.layout q (value active b q log) log := by
  cases active <;> simp only [program,Bool.false_eq_true,ite_false,ite_true,value,run_nop,run_ifBlank]
  have h : Inline.layout (m:=m) q [] log 2=log := by simp [Inline.layout,Nat.mod_eq_of_lt (by omega : 2 < m + 3)]
  rw [h]
  have set (v : W) : Function.update (Inline.layout (m:=m) q [] log) 1 v=Inline.layout q v log := by
    funext i
    by_cases e : i=1
    · subst i;simp [Inline.layout]
    · have ne : i.val≠1 := fun f => e (Fin.ext (by simpa using f))
      rw [Function.update_of_ne e]
      simp [Inline.layout,ne]
  split
  · simpa [run_prim,Prim.apply,Inline.layout] using (set [b])
  · simp only [run_seq,run_prim,Prim.apply]
    have one : Inline.layout (m:=m) q [] log 1=[] := by simp [Inline.layout]
    rw [one,set]
    have a : Inline.layout (m:=m) q [true] log 0=q := rfl
    have c : Inline.layout (m:=m) q [true] log 1=[true] := by simp [Inline.layout]
    rw [a,c,←set [true],Function.update_idem]
    exact set _
noncomputable def routine (m : ℕ) (active b : Bool) (C : ℕ) : Relay.FwdRoutine (m+3) 1 :=
  let p := program m active b
  fwdF (liftOps (ops':=1) (XProg.prog p).compile) ((XProg.prog p).timeBoundT (fun _ => C))
theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (m : ℕ) (active b : Bool) (C : ℕ) (q log : W)
    (hq : q.length≤C) (hl : log.length≤C) : Relay.FwdRuns O (routine m active b C) (Inline.layout q [] log)
      (fun u => PMF.pure (Inline.layout q (value active b q log) log,u)) := by
  let p := program m active b
  have lf : p.LoopFree := by cases active <;> simp [p,program,LoopFree,Prog.nop]
  have cf : p.CoinFree := by cases active <;> rfl
  have h := (srunsProg (.prog p) (wf_of_lf _ lf) (fun _ => C)).lift (ops':=1)
  have fits : Fits (Inline.layout (m:=m) q [] log) (fun _ => C) := by
    intro i;simp only [Inline.layout];split_ifs <;> simp_all
  simpa [routine,p,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ cf,law,ProbOracleComp.runWith_sample]
    using fwdRuns_of_sruns O _ _ h _ fits
end Foundations.GuardedExitPort
