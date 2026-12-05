import Definitions.Def_Foundations_CramerShoup_MBase

/-!
# Bounded tuple routing stages

A routing block is a loop-free deterministic tape program with a primitive-count
certificate. Reading a frame, writing a frame, copying a register and emitting
a constant can be composed before compiling the block into a clocked machine.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.DHM ElGamalM

structure Route (n : ℕ) where
  prog : Prog 42
  loops : prog.LoopFree
  coins : prog.CoinFree
  weight : ℕ
  count : pcount prog ≤ weight * (n+1)

namespace Route
variable {n : ℕ}

def seq (a b : Route n) : Route n where
  prog := a.prog ⨾ b.prog
  loops := ⟨a.loops,b.loops⟩
  coins := SchnorrImpl.cf_seq a.coins b.coins
  weight := a.weight+b.weight
  count := by simpa [pcount, Nat.add_mul] using Nat.add_le_add a.count b.count

def read (o i : Fin 42) : Route n where
  prog := rdN o i 41 n
  loops := lf_rdN _ _ _ _
  coins := cf_rdN _ _ _ _
  weight := 8
  count := by rw [pcount_rdN]; omega

def write (o i : Fin 42) : Route n where
  prog := frmN o i n
  loops := lf_frmN _ _ _
  coins := cf_frmN _ _ _
  weight := 5
  count := by rw [pcount_frmN]; omega

def copy (o i : Fin 42) : Route n where
  prog := .prim (.copy o i)
  loops := trivial
  coins := rfl
  weight := 1
  count := by change 1 ≤ 1*(n+1); omega

def clear (o : Fin 42) : Route n where
  prog := .prim (.clear o)
  loops := trivial
  coins := rfl
  weight := 1
  count := by change 1 ≤ 1*(n+1); omega

def literal (o : Fin 42) (w : List Bool) : Route n where
  prog := NumberKit.emitW o (w.take n)
  loops := lf_emitW _ _
  coins := NumberKit.coinFree_emitW _ _
  weight := 1
  count := by rw [pcount_emitW, List.length_take]; omega

def decode : Route n where
  prog := dec1P 30 31 32 33 34 35 36 n
  loops := lf_dec1P _ _ _ _ _ _ _ _
  coins := cf_dec1P _ _ _ _ _ _ _ _
  weight := 25
  count := by rw [pcount_dec1P]; omega

theorem decode_out (s : Store 42) (ho : s 31 = []) (hf : s 34 = []) (hd : s 36 = [])
    (hw : (s 30).length ≤ n) : run (decode (n := n)).prog s 31 = StreamCipher.dec1 (s 30) :=
  run_dec1P (by constructor <;> decide) _ s ho hf hd hw

theorem decode_other (s : Store 42) (j : Fin 42) (hj : j.val < 30 ∨ 36 < j.val) :
    run (decode (n := n)).prog s j = s j := by
  apply run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ _)
  apply dec1P_preserves <;> intro h <;> subst j <;> simp at hj

theorem run_read {o i : Fin 42} (hoi : o ≠ i) (ho : o ≠ 41) (hi : i ≠ 41)
    (s : Store 42) (x tail : List Bool) (h : s i = MultiTapeTM.frame x ++ tail)
    (h0 : s o = []) (hd : s 41 = []) (hn : x.length < n) :
    run (read (n := n) o i).prog s = Function.update (Function.update s o x) i tail := by
  rw [read, run_rdN hoi ho hi x tail n s h hd hn, h0, List.nil_append]

theorem run_write {o i : Fin 42} (hoi : o ≠ i) (s : Store 42) (a x : List Bool)
    (ho : s o = a) (hi : s i = x) (hn : x.length ≤ n) :
    run (write (n := n) o i).prog s = Function.update (Function.update s o (a ++ MultiTapeTM.frame x)) i [] := by
  rw [write, run_frmN hoi n s (hi ▸ hn), ho, hi]

theorem run_copy (o i : Fin 42) (s : Store 42) {x : List Bool} (hi : s i = x) :
    run (copy (n := n) o i).prog s = Function.update s o x := by
  simp [copy, run_prim, Prim.apply, hi]

theorem run_literal (o : Fin 42) (s : Store 42) (w : List Bool) (hl : w.length ≤ n) (ho : s o = []) :
    run (literal (n := n) o w).prog s = Function.update s o w := by
  simp [literal, NumberKit.run_emitW, List.take_of_length_le hl, ho]

theorem shape (r : Route n) : ShapeX 0 (.nop 3) (.nop 3) r.prog 2 (r.weight*(n+1)) where
  lf_setup := trivial
  cf_setup := rfl
  wf_setup := trivial
  ng_core := rfl
  wf_core := trivial
  tbC_core := by decide
  tbD_core := by decide
  lf_post := r.loops
  cf_post := r.coins
  wf_post := wf_of_lf _ r.loops
  pc_pre := by decide
  pc_post := r.count

noncomputable def machine (C : CramerShoup.Comp) (r : Route (Nb C)) : Machine :=
  machB 0 (.nop 3) (.nop 3) r.prog (nn C)

theorem run_machine (C : CramerShoup.Comp) (r : Route (Nb C)) (x : List Bool) :
    (machine C r).run x = PMF.pure (run r.prog (inputStore 0 (x.take (nn C+1))) 1) := by
  rw [machine, run_machBX_zero r.shape, run_nop, run_nop]
  have h (y : List Bool) : Function.update (inputStore (0 : Fin 42) y) 2 [] = inputStore 0 y := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [inputStore]
    · simp [hi]
  rw [h]

theorem run_machine_le (C : CramerShoup.Comp) (r : Route (Nb C)) {x : List Bool} (hx : x.length ≤ nn C) :
    (machine C r).run x = PMF.pure (run r.prog (inputStore 0 x) 1) := by
  rw [run_machine, List.take_of_length_le (by omega)]

theorem deterministic (C : CramerShoup.Comp) (r : Route (Nb C)) : (machine C r).Deterministic :=
  deterministic_machBX r.shape _

theorem cost (C : CramerShoup.Comp) (t : ℕ) (r : Route (Nb C)) (h : r.weight ≤ 1000) :
    (machine C r).cost ≤ KMX * X C t ^ 4 := by
  have hn := nn_le C t
  have hN := Nb_le C t
  have h1 := one_le_X C t
  have hw := Nat.mul_le_mul_right (Nb C+1) h
  apply machCostX r.shape
  · decide
  · exact h1
  · omega
  · omega
  · omega

end Route
end Foundations.CSM
