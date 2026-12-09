import Definitions.Def_Foundations_RSATDF_InvModProg
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# A binary modular-inverse machine for Shamir's trick

For W-bit inputs f and e, concatenate the two little-endian words on one
input tape. Moving its first W bits to the operand register leaves the
modulus in place. The existing 47-tape extended Euclidean program returns
a W-bit coefficient t with t f congruent to 1 modulo e. Its quotient
floor(t f / e) supplies the other, negative Bézout coefficient.
-/

namespace Foundations.BezoutInverseMachine

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog
open Foundations.RSATDF.MRProg (reg size_le_pcount coinFree_seq)
open Foundations.RSATDF.InvModP

def readOperand (W : ℕ) := NumberKit.moveN (reg iA) (reg iN) W

def prefixP (W : ℕ) := readOperand W ⨾ pre W

def program (W : ℕ) := prefixP W ⨾ main

noncomputable def machine (W : ℕ) : Machine :=
  (XProg.prog (program W)).toMachineB (reg iN) (reg iOUT) (2*W)

def coefficient (W f e : ℕ) : List Bool :=
  run (invProg W) (Function.update (inputStore (reg iA) (toBits W f)) (reg iN) (toBits W e))
    (reg iOUT)

theorem wf (W : ℕ) : (program W).WF :=
  ⟨⟨NumberKit.wf_moveN .., (wf_invProg W).1⟩, wf_main⟩

theorem cf (W : ℕ) : (program W).CoinFree :=
  coinFree_seq (coinFree_seq (NumberKit.coinFree_moveN ..) (by
    have h := coinFree_invProg W
    exact (Bool.and_eq_true_iff.mp h).1)) coinFree_main

theorem run_machine (W f e : ℕ) :
    (machine W).run (toBits W f ++ toBits W e) = PMF.pure (coefficient W f e) := by
  rw [machine, XProg.run_toMachineB (.prog (program W)) (wf W), Kit.law_eq_run_flat_of_coinFree (.prog (program W)) (cf W),
    PMF.pure_map, List.take_of_length_le (by simp; omega)]
  change PMF.pure (run main (run (pre W) (run (readOperand W)
    (inputStore (reg iN) (toBits W f ++ toBits W e)))) (reg iOUT)) = _
  have hn : reg iA ≠ reg iN := by decide
  have hl : run (readOperand W) (inputStore (reg iN) (toBits W f ++ toBits W e)) =
      Function.update (inputStore (reg iA) (toBits W f)) (reg iN) (toBits W e) := by
    rw [readOperand, NumberKit.run_moveN hn]
    have t : (toBits W f ++ toBits W e).take W = toBits W f := by
      simpa using (List.take_append_length (l₁ := toBits W f) (l₂ := toBits W e))
    have d : (toBits W f ++ toBits W e).drop W = toBits W e := by
      simpa using (List.drop_append_length (l₁ := toBits W f) (l₂ := toBits W e))
    funext i
    by_cases h : i = reg iN
    · subst i; simp [inputStore,d]
    by_cases h' : i = reg iA
    · subst i; simp [inputStore,h,t]
    · simp [inputStore,h,h']
  rw [hl]
  rfl

private theorem read_count (W : ℕ) :
    (readOperand W).LoopFree ∧ (readOperand W).pcount = 2*W + 1 := by
  induction W with
  | zero => exact ⟨trivial,rfl⟩
  | succ W ih =>
    refine ⟨⟨trivial,trivial,ih.1⟩, ?_⟩
    change 1 + (1 + (readOperand W).pcount) = _
    rw [ih.2]; omega

/-- Bounds on the prefix primitives, the longest live word and the compiled states. -/
def count (W : ℕ) := 10*W+20
def width (W : ℕ) := 2*W+1+count W
def states (W : ℕ) := 60*count W + main.size + 2*W+5

/-- Uniform in W: the clock has fixed degree max(2,tbD main), and the
description bound is quadratic in W. All coefficients depend only on the
fixed Euclidean loop. -/
def bound (W : ℕ) :=
  (2*(2*W+1)+2) + count W*(2*width W+5) + tbC main*(width W+1)^tbD main +
    (2*width W+2) + 6*states W*3^47*(192+states W)

theorem cost (W : ℕ) : (machine W).time + (machine W).descLen ≤ bound W := by
  have hlf : (prefixP W).LoopFree := ⟨(read_count W).1, loopFree_pre W⟩
  have hc : (prefixP W).pcount = count W := by
    simp [prefixP,pcount,(read_count W).2,pcount_pre,count]; omega
  let cap := 2*W+1
  let m := lenBound (prefixP W) cap
  have hm : m ≤ width W := by
    simpa [m,width,cap,hc] using lenBound_le_pcount _ hlf cap
  have ht := timeBound_le_pcount _ hlf cap
  rw [hc] at ht
  have ht' : timeBound (program W) cap ≤
      count W*(2*width W+5)+tbC main*(width W+1)^tbD main := by
    change timeBound (prefixP W) cap + timeBound main m ≤ _
    apply Nat.add_le_add ht
    exact (timeBound_le main noGrow_main m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  have hl : lenBound (program W) cap ≤ width W := by
    change lenBound main m ≤ _
    rw [lenBound_eq main noGrow_main]; exact hm
  have hi : ∀ i, inputBound (reg iN) cap i ≤ cap := by
    intro i; simp [inputBound, Function.update_apply]; split <;> omega
  obtain ⟨h1,h2⟩ := Kit.xubp_prog (ubp_global (program W) cap) _ hi
  have htime : (machine W).time ≤ (2*(2*W+1)+2) +
      (count W*(2*width W+5)+tbC main*(width W+1)^tbD main) + (2*width W+2) := by
    rw [machine,XProg.time_toMachineB,XProg.totalTimeB]
    apply Nat.add_le_add (Nat.add_le_add_left (h1.trans ht') _)
    have hlen := (h2 (reg iOUT)).trans hl
    dsimp only [cap] at hlen
    omega
  let ns := (program W).size+(2*W+3)+2
  have hs : ns ≤ states W := by
    have h := size_le_pcount _ hlf
    rw [hc] at h
    change (prefixP W).size + main.size + (2*W+3) + 2 ≤ _
    unfold states; omega
  have hb : Machine.entryBits 47 ns 0 ≤ 192+states W := by
    have h : ns.size ≤ ns := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [Machine.entryBits]; omega
  have hd : (machine W).descLen ≤ 6*states W*3^47*(192+states W) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state,XProg.size_prog]
    change 6*ns*3^47*3^0*Machine.entryBits 47 ns 0 ≤ _
    simp only [pow_zero,mul_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) hb
  unfold bound
  omega

end Foundations.BezoutInverseMachine
