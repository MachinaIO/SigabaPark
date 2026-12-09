import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifySyntax

/-! # Final framing and comparisons for threshold verification requests -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM

def win (H : ℕ) : Prog 42 := frmL 14 H [1,2,3,6,33] ⨾ frmN 41 14 (10*H+5) ⨾ .prim (.snoc 41 true)
def lose : Prog 42 := putW 41 noPacket
def gate (H t : ℕ) : Prog 42 := .prim (.copy 8 6) ⨾ .prim (.copy 9 33) ⨾ frmL 10 H [8,9] ⨾
  putW 11 (unary t) ⨾ .prim (.eq 21 11 12) ⨾ .prim (.eq 4 10 13) ⨾
  .ifBlank 20 (.ifBit 12 (.ifBit 13 (win H) lose) lose) lose

theorem run_win (H : ℕ) (s : Store 42) (h14 : s 14 = []) (h41 : s 41 = [])
    (hs : ∀ i ∈ ([1,2,3,6,33] : List (Fin 42)), (s i).length ≤ H) :
    run (win H) s 41 = yesPacket (s 1) (s 2) (s 3) (s 6) (s 33) := by
  have h := PackTape.tuple_len s [1,2,3,6,33] H hs
  simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil] at h
  rw [win,run_seq,run_frmL_full 14 H [1,2,3,6,33] _ (by decide) (by decide) hs,run_seq,
    run_frmN (by decide) _ _ (by simp [h14]; omega),run_prim]
  simp [yesPacket,Prim.apply,clrL,h14,h41]

theorem run_gate (H n t b : ℕ) (s : Store 42) (w : Word) (hs : ∀ i ∈ ([1,2,3,6,33] : List (Fin 42)), (s i).length ≤ H)
    (h4 : s 4 = w) (h6 : s 6 = iw w) (h33 : s 33 = encodeTuple (shares t b w))
    (h20 : s 20 = (parsedI n w).2) (h21 : s 21 = unary (parsedI n w).1.length)
    (h10 : s 10 = []) (h14 : s 14 = []) (h41 : s 41 = []) :
    run (gate H t) s 41 = packet n t b (s 1) (s 2) (s 3) w := by
  have h6' := hs 6 (by decide)
  have h33' := hs 33 (by decide)
  have e (x y : ℕ) : unary x = unary y ↔ x = y := by
    constructor
    · intro h; simpa [unary] using congrArg List.length h
    · rintro rfl; rfl
  simp only [gate,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 10 H [8,9] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [h6',h33'])]
  simp only [run_putW,run_ifBlank,run_ifBit,hd]
  generalize hz : encodeTuple [iw w,encodeTuple (shares t b w)] = z
  by_cases hr : (parsedI n w).2 = [] <;> by_cases hc : (parsedI n w).1.length = t <;>
    by_cases he : w = z <;>
    (first | have hz' : (w = z) = True := eq_true he | have hz' : (w = z) = False := eq_false he) <;>
    simp [Function.update_apply,clrL,h4,h6,h33,h20,h21,h10,e,hr,hc,hz,hz',packet,syntaxOK,lose,run_putW] <;> simp_all only [ite_true,ite_false,decide_true,decide_false]
  rw [run_win _ _ (by simp [clrL,h14]) (by simp [clrL,h41]) (by
    intro i hi; have h := hs i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> simpa [clrL] using h)]
  simp [clrL,h6,h33]
  rw [of_eq_true hz']

end Foundations.GenericThresholdSig.VerifyTape
