import Definitions.Def_Foundations_ParallelInnerRuntime


/-! Fold the response vector returned by the masked inner oracle and run the supplied outer evaluator. -/
namespace Foundations.ParallelReplyFold
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)
private theorem xor_nil (q : W) : OTP.xorWord q []=q := by induction q <;> simp_all
private theorem normalize (n : ℕ) (q : W) : OTP.xorWord (List.replicate n false) q=PRF.funWord (PRF.wordFun n q) := by
  induction n generalizing q with
  | zero => simp [PRF.funWord]
  | succ n ih =>
    cases q with
    | nil => simp [xor_nil,PRF.funWord,PRF.wordFun,List.replicate_succ]
    | cons a q => simp [List.replicate_succ,PRF.funWord,List.ofFn_succ,PRF.wordFun]
                  rw [ih];congr 1
def pad (n : ℕ) : Prog 42 := putW 41 (List.replicate n false) ⨾ .prim (.carry OTP.xorOp 41 0)
noncomputable def block (n : ℕ) := boundedM (pad n) n
def bits (n : ℕ) (x : W) := PRF.wordFun n (x.take (n+1))
theorem word (n : ℕ) (x : W) : (block n).run x=PMF.pure (PRF.funWord (bits n x)) := by
  have p := coinFree_putW (41:Fin 42) (List.replicate n false)
  rw [block,run_boundedM _ (show (pad n).LoopFree from ⟨loopFree_putW ..,trivial⟩)
    (show (pad n).CoinFree from EtMR.cf_seq2 p rfl)]
  simp only [pad,run_seq,run_putW,run_prim,Prim.apply]
  exact congrArg PMF.pure (normalize n _)
noncomputable def first (C : ℕ) := parseM [1,2] (.prim (.copy 41 1)) (C+1) (4*C+4)
theorem extract (C : ℕ) (v q : W) (hv : v.length≤C) (hq : q.length≤C) :
    (first C).run (encodeTuple [v,q])=PMF.pure v := by
  rw [first,run_parseM _ (by unfold Reserved;decide) _ (by trivial) (by rfl) _ _ _ rfl
    (by intro z h;simp at h;rcases h with rfl|rfl <;> omega) (by simp [PRFMAC.length_two];omega)]
  rfl
noncomputable def machine (n L C : ℕ) (E : Machine) :=
  (first C).andThenLin ((ParallelRuntimeFold.machine n n L (block n)).andThenLin E)
theorem tag {n : ℕ} (hn : 0<n) (L C : ℕ) (E : Machine) (g : Block n → Block n)
    (outer : ∀ x,E.run (PRF.funWord x)=PMF.pure (PRF.funWord (g x))) (ys : List (Block n)) (q : W)
    (fit : (ys.flatMap PRF.funWord).length≤C) (hq : q.length≤C) (limit : ys.length≤L) :
    (machine n L C E).run (encodeTuple [ys.flatMap PRF.funWord,q])=PMF.pure (PRF.funWord (g ys.sum)) := by
  rw [machine,Machine.run_andThenLin,extract C _ q fit hq,PMF.pure_bind,Machine.run_andThenLin,List.flatMap_def,
    ParallelRuntimeFold.fold n L hn (block n) (bits n) (word n) (ys.map PRF.funWord)
      (by intro y h;obtain ⟨a,_,rfl⟩ := List.mem_map.mp h;exact PRF.funWord_length _)
      (by simpa using limit),PMF.pure_bind,outer]
  have idb (y : Block n) : bits n (PRF.funWord y)=y := by
    rw [bits,List.take_of_length_le (by rw [PRF.funWord_length];omega),PRF.wordFun_funWord]
  simp [List.map_map,Function.comp_def,idb]
end Foundations.ParallelReplyFold
