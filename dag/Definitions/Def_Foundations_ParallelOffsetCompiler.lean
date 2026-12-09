import Definitions.Def_Foundations_ParallelOffsetRelay

/-! # Full native query translation for the PMAC0 position-mask layer
Canonical position and message blocks map to the field offset. Every other word
has a specified deterministic result from a bounded tape computation. -/
namespace Foundations.ParallelOffsetCompiler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open SigabaNeo.Lattices.Algo
open ParallelOffsetMachine (W machine setup core post)
open ParallelOffsetRelay (word)
noncomputable def cut (w : ℕ) := boundedM (mvL 41 0 (2*w)) (2*w)
theorem slice (w : ℕ) (x : W) : (cut w).run x=PMF.pure (x.take (2*w)) := by
  rw [cut,run_boundedM _ (lf_mvL ..) (cf_mvL ..)]
  simp [run_mvL (show (41:Fin 42)≠0 by decide),inputStore,List.take_take]

noncomputable def evaluator (w p k : ℕ) := (cut w).andThenLin (machine w p k)
def code (w p k : ℕ) (x : W) := post.run (core.run ((setup w p k).run
  (Function.update (inputStore 0 (x.take (2*w))) 2 []))) 1
theorem eval (w p k : ℕ) (x : W) : (evaluator w p k).run x=PMF.pure (code w p k x) := by
  rw [evaluator,Machine.run_andThenLin,slice,PMF.pure_bind,ParallelOffsetMachine.machine,
    DHM.run_mach (ParallelOffsetMachine.shape w p k) _ (by simp),BitString.uniformList_zero,PMF.pure_map]
  rfl

private theorem pure_inj {α : Type} (x y : α) (eq : PMF.pure x=PMF.pure y) : x=y := by
  have h : x ∈ (PMF.pure x).support := by simp
  rw [eq,PMF.mem_support_pure_iff] at h
  exact h

attribute [local irreducible] machine code
theorem on_width (w p k : ℕ) (q : W) (len : q.length≤2*w) : PMF.pure (code w p k q)=(machine w p k).run q := by
  have h := (eval w p k q).symm
  rw [evaluator,Machine.run_andThenLin,slice,List.take_of_length_le len,PMF.pure_bind] at h
  exact h

theorem canonical {p L : ℕ} [NeZero p] (w : ℕ) (hw : 0<w) (room : 2*p≤2^w) (idx : Fin L ↪ ZMod p)
    (k : ZMod p) (x : Fin L × ZMod p) :
    code w p k.val (word w (idx x.1)++word w x.2)=word w (ParallelMaskPrime.offset idx k x) := by
  have pos := NeZero.pos p
  have size : p<2^w := by omega
  have h := ParallelOffsetMachine.law w p k.val (word w (idx x.1)) (word w x.2) (length_toBits ..) (length_toBits ..)
    hw room size k.val_lt (by rw [word,ModArith.toBits_lt_val ((idx x.1).val_lt.trans size)];exact (idx x.1).val_lt)
    (by rw [word,ModArith.toBits_lt_val (x.2.val_lt.trans size)];exact x.2.val_lt)
  let q := word w (idx x.1)++word w x.2
  have len : q.length≤2*w := by simp [q,word,length_toBits];omega
  have v : (ParallelMaskPrime.offset idx k x).val=(x.2.val+(idx x.1).val*k.val)%p := by
    rw [ParallelMaskPrime.offset,ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
  have field : (machine w p k.val).run q=PMF.pure (word w (ParallelMaskPrime.offset idx k x)) := by
    simpa only [q,word,v,ModArith.toBits_lt_val ((idx x.1).val_lt.trans size),ModArith.toBits_lt_val (x.2.val_lt.trans size)] using h
  exact pure_inj _ _ ((on_width w p k.val q len).trans field)

noncomputable def compiled (w p k R : ℕ) (A : Machine 1) :=
  let M := evaluator w p k
  KeyedMachineRelay.reduction M A M.time R
theorem law {σ : Type} (w p k R : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (size : ∀ q u,∀ z ∈ (O (0,code w p k q) u).support,z.1.length≤R) (x : W) (u : σ) :
    let M := evaluator w p k
    (compiled w p k R A).cost ≤ KeyedMachineRelay.overhead M A.time M.time R*A.cost ∧
      (compiled w p k R A).runWith O x u =
        (A.runWith (EncodedPRFForward.joined O (code w p k)) x ((),u)).map (fun z => (z.1,z.2.2)) := by
  apply KeyedMachineRelay.law (evaluator w p k) _ A _ R (fun q _ => eval w p k q) _ O size
  intro q _
  exact MLoop.length_le_time_of_mem_run _ q _ (by rw [eval];simp)
end Foundations.ParallelOffsetCompiler
