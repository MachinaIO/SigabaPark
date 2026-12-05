import Definitions.Def_Foundations_SubsetSumVerifyTape

/-! Runtime subset accumulation for the known-key correction in accountable BLS. -/
namespace Foundations.ThresholdBLSSelectedSum
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ModArith SubsetSumVerifyTape

def prepare (w n q : ℕ) : Prog 20 :=
  NumberKit.moveN 6 0 (n*w) ⨾ putW 3 (toBits w q) ⨾ putW 4 (toBits w 0)

def program (w n q : ℕ) := prepare w n q ⨾ scan w n

noncomputable def machine (w n q : ℕ) := (program w n q).toMachine 0 4 (n*w+n)

theorem flags (w n q : ℕ) : (program w n q).WF ∧ (program w n q).CoinFree := by
  have a := NumberKit.coinFree_moveN (6 : Fin 20) 0 (n*w)
  have b := coinFree_putW (3 : Fin 20) (toBits w q)
  have c := coinFree_putW (4 : Fin 20) (toBits w 0)
  exact ⟨⟨⟨NumberKit.wf_moveN ..,wf_putW ..,wf_putW ..⟩,(scan_flags ..).1⟩,
    by simpa [program,prepare,CoinFree,coinFreeB] using And.intro (And.intro a (And.intro b c)) (scan_flags w n).2⟩

theorem sum (w n q : ℕ) [NeZero q] (hw : 2*q≤2^w) (a : Fin n → ZMod q) (x : BitString n) :
    (ThresholdBLSSelectedSum.machine w n q).run (weights w a ++ List.ofFn x)=PMF.pure (toBits w (BitString.SubsetSum.hash a x).val) := by
  have len : (weights w a).length=n*w := by simp [weights,List.length_flatten,Function.comp_def]
  let init := inputStore (0 : Fin 20) (weights w a ++ List.ofFn x)
  let s := run (prepare w n q) init
  have state : s=Function.update (Function.update (Function.update (Function.update init 6 (weights w a)) 0 (List.ofFn x)) 3 (toBits w q)) 4 (toBits w 0) := by
    simp [s,prepare,run_seq,NumberKit.run_moveN (by decide : (6:Fin 20)≠0),run_putW,init,inputStore,←len]
  have clean : Clean s := by
    rw [state]
    repeat first | apply keep _ (by decide)
    intro i hi
    have hn : i≠0 := by intro e;subst i;simp at hi
    simp [init,inputStore,hn]
  have h := scan_law hw n a x s [] 0 (by simp [state]) (by simp [state]) (by simp [state]) (by simp [state]) clean
  rw [machine,run_toMachine _ (flags ..).1 _ _ _ _ (by simp [len]),law_eq_run_of_coinFree _ (flags ..).2,PMF.pure_map]
  apply congrArg PMF.pure
  simpa [program,run_seq,s,init] using h.2.2.2.2.1

end Foundations.ThresholdBLSSelectedSum
