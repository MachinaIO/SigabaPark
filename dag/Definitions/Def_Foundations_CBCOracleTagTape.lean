import Definitions.Def_Foundations_CBC_RedLaw
import Definitions.Def_Foundations_CBCFixedForgery

/-! # Initialize and finalize zero-IV CBC for an exact-length oracle query -/
namespace Foundations.CBCOracleTagTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR GlueP GGMHM
abbrev W := List Bool

def keep := EtMR.keepP
def valid (n : ℕ) : Prog 42 :=
  .prim (.copy 30 31) ⨾ putW 33 (List.replicate n false) ⨾ keep [2,30,31,33]
def invalid : Prog 42 := keep [2]
def check (n : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank 39 (valid n) invalid
  | k+1 => .ifBlank 39 invalid (.prim (.tail 39) ⨾ check n k)
def init (n l : ℕ) : Prog 42 := .prim (.copy 31 39) ⨾ check n l
def last : Prog 42 := .prim (.copy 1 33) ⨾ keep [1,2]

theorem flags (n l : ℕ) : (init n l).LoopFree ∧ (init n l).CoinFree := by
  have a : (valid n).LoopFree ∧ (valid n).CoinFree :=
    ⟨⟨trivial,loopFree_putW ..,lf_keepP ..⟩,cf_seq2 rfl (cf_seq2 (coinFree_putW ..) (cf_keepP ..))⟩
  have b : invalid.LoopFree ∧ invalid.CoinFree := ⟨lf_keepP ..,cf_keepP ..⟩
  have go : (check n l).LoopFree ∧ (check n l).CoinFree := by
    induction l with
    | zero => exact ⟨⟨a.1,b.1⟩,cf_ifBlank' a.2 b.2⟩
    | succ l ih => exact ⟨⟨b.1,trivial,ih.1⟩,cf_ifBlank' b.2 (cf_seq2 rfl ih.2)⟩
  exact ⟨⟨trivial,go.1⟩,cf_seq2 rfl go.2⟩

def start (n : ℕ) (x : W) := CBCR.VR x x (List.replicate n false) []
def reject := CBCR.VR [] [] [] []

theorem scan (n l : ℕ) (s : Store 42) (hs : s 2=[true]) :
    (check n l).run s = if (s 39).length=l then start n (s 31) else reject := by
  have ha (v : Store 42) (h : v 2=[true]) : (valid n).run v=start n (v 31) := by
    funext j
    simp only [valid,run_seq,run_prim,Prim.apply,run_putW,keep,run_keepP,start,CBCR.VR_apply]
    split_ifs <;> simp_all [Function.update_apply,CBCR.VR_apply]
  have hb (v : Store 42) (h : v 2=[true]) : invalid.run v=reject := by
    funext j
    simp only [invalid,keep,run_keepP,reject,CBCR.VR_apply,List.mem_cons,List.not_mem_nil,or_false]
    split_ifs <;> simp_all
  induction l generalizing s with
  | zero => rw [check,run_ifBlank];split <;> simp_all [List.length_eq_zero_iff]
  | succ l ih =>
    rw [check,run_ifBlank]
    split
    · next h => simp [h,hb s hs]
    · next h =>
      rw [run_seq,run_prim,ih _ (by simpa [Prim.apply] using hs)]
      have ne := List.length_pos_iff.mpr h
      simp only [Prim.apply,Function.update_self,Function.update_of_ne (by decide : (31:Fin 42)≠39),List.length_tail]
      simp only [show (s 39).length - 1 = l ↔ (s 39).length=l+1 by omega]

theorem run_init (p : Cipher.Params) (n l : ℕ) (q : W) (hl : l ≤ EtMR.Lq p.msgLens) :
    (init n l).run (CTRR.W1 p q)=if q.length=l then start n q else reject := by
  rw [init,run_seq,run_prim,scan _ _ _ (by simp [Prim.apply,CTRR.W1,lv])]
  simp only [Prim.apply,Function.update_self,Function.update_of_ne (by decide : (39:Fin 42)≠31)]
  change (if (q.take _).length=l then start n (q.take _) else reject)=_
  rw [List.length_take]
  by_cases h : q.length=l
  · rw [if_pos h,List.take_of_length_le (by omega),if_pos (by omega)]
  · rw [if_neg h,if_neg (by omega)]

theorem last_flags : last.LoopFree ∧ last.CoinFree := ⟨⟨trivial,lf_keepP ..⟩,cf_seq2 rfl (cf_keepP ..)⟩

theorem run_last (msg rem c pad : W) : last.run (CBCR.VR msg rem c pad)=lv c [true] := by
  funext i
  simp only [last,run_seq,run_prim,Prim.apply,keep,run_keepP,CBCR.VR_apply,lv]
  split_ifs <;> simp_all [Function.update_apply,CBCR.VR_apply]

end Foundations.CBCOracleTagTape
