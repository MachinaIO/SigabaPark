import Definitions.Def_Foundations_SigmaOrRawPlanted

namespace Foundations.SigmaOrRawChallenge
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP ElGamalM GGMHM ShamirRoot
abbrev Word := List Bool
def pass : Prog 42 := .prim (.copy 41 1)
def reject : Prog 42 := putW 41 (encodeTuple [[]])
def check : ℕ → Prog 42
  | 0 => .ifBlank 2 pass reject
  | h+1 => dropL 2 h ⨾ .ifBlank 2 reject (.prim (.tail 2) ⨾ .ifBlank 2 pass reject)
theorem shape (h : ℕ) : (check h).LoopFree ∧ (check h).CoinFree := by
  have rf : reject.LoopFree := loopFree_putW .. 
  have rc : reject.CoinFree := coinFree_putW ..
  cases h with
  | zero => exact ⟨⟨trivial,rf⟩,Bool.and_eq_true_iff.mpr ⟨rfl,rc⟩⟩
  | succ h => exact ⟨⟨lf_dropL ..,rf,trivial,trivial,rf⟩,
      SchnorrM.SchnorrImpl.cf_seq (cf_dropL ..) (Bool.and_eq_true_iff.mpr ⟨rc,SchnorrM.SchnorrImpl.cf_seq rfl (Bool.and_eq_true_iff.mpr ⟨rfl,rc⟩)⟩)⟩
theorem eval (h : ℕ) (s : Store 42) :
    run (check h) s 41=if (s 2).length=h then s 1 else encodeTuple [[]] := by
  cases h with
  | zero =>
    cases eq : s 2 <;> simp [check,run_ifBlank,eq,pass,reject,run_putW,run_prim,Prim.apply]
  | succ h =>
    rw [check,run_seq,run_dropL,run_ifBlank]
    cases eq : (s 2).drop h with
    | nil =>
      have len := List.drop_eq_nil_iff.mp eq
      simp [eq,reject,run_putW,show (s 2).length≠h+1 by omega]
    | cons b rest =>
      have len := congrArg List.length eq
      simp only [List.length_drop,List.length_cons] at len
      cases rest with
      | nil => simp [eq,pass,run_seq,run_prim,Prim.apply,run_ifBlank,show (s 2).length=h+1 by simp at len;omega]
      | cons b' t => simp [eq,reject,run_seq,run_prim,Prim.apply,run_ifBlank,run_putW,show (s 2).length≠h+1 by simp at len;omega]
noncomputable def stage (N h : ℕ) : Stage := ⟨parseM [1,2] (check h) (N+1) N,_,cost_parseM_le _ (shape h).1 _ _⟩
theorem law (N h : ℕ) (z c : Word) (fit : (encodeTuple [z,c]).length≤N) :
    (stage N h).M.run (encodeTuple [z,c])=PMF.pure (if c.length=h then z else encodeTuple [[]]) := by
  have l := (Cascade.PacketRoute.field_len [z,c] c (by simp)).trans fit
  have k := (Cascade.PacketRoute.field_len [z,c] z (by simp)).trans fit
  rw [stage,run_parseM _ (by unfold Reserved;decide) _ (shape h).1 (shape h).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) fit,eval]
  simp [ld,updApp]
theorem count (h : ℕ) : (check h).pcount≤h+16 := by
  cases h <;> simp [check,pass,reject,pcount,pcount_dropL,pcount_putW,encodeTuple_cons,encodeTuple_nil] <;> omega
end Foundations.SigmaOrRawChallenge
