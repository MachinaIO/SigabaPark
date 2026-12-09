import Definitions.Def_Foundations_NMAC_ForwardInline
import Definitions.Def_Foundations_GlueP

/-! # Key selection for the NMAC forwarding handler

A fresh draw occupies tape 38. On a subsequent call the stored frame on
tape 2 supplies the key, including when that frame represents an empty key. -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM

def keyRegs : List (Fin 42) := [1,2]

def selectKey (B : ℕ) : Prog 42 :=
  .ifBlank 2 (.prim (.copy 4 38)) (rdN 4 2 5 (B+1))

def keyP (B : ℕ) : Prog 42 := selectKey B ⨾ frmL 41 B [1,4]

noncomputable def keyMachine (k B : ℕ) := parseCM keyRegs k (keyP B) (B+1) B

theorem key_lf (B : ℕ) : (keyP B).LoopFree :=
  ⟨⟨trivial,lf_rdN ..⟩,lf_frmL ..⟩

theorem key_cf (B : ℕ) : (keyP B).CoinFree := by
  apply EtMR.cf_seq2 _ (cf_frmL ..)
  have h := cf_rdN (4 : Fin 42) 2 5 (B+1)
  simpa [selectKey,CoinFree,coinFreeB] using h

def kStore (q w a : List Bool) := Function.update (ld keyRegs [q,w]) 38 a

private theorem packKey (B : ℕ) (s : Store 42) (q a : List Bool) (hq : s 1 = q)
    (ha : s 4 = a) (ho : s 41 = []) (h₁ : q.length ≤ B) (h₂ : a.length ≤ B) :
    run (frmL 41 B [1,4]) s 41 = encodeTuple [q,a] := by
  rw [run_frmL 41 B [1,4] _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl) <;> simp_all),ho]
  simp [hq,ha]

theorem select_none (q a : List Bool) (B : ℕ) (hq : q.length ≤ B) (ha : a.length ≤ B) :
    run (keyP B) (kStore q [] a) 41 = encodeTuple [q,a] := by
  rw [keyP,run_seq,selectKey,run_ifBlank,if_pos (by rfl),run_prim]
  exact packKey _ _ _ _ rfl rfl rfl hq ha

theorem select_some (q a c : List Bool) (B : ℕ) (hq : q.length ≤ B) (ha : a.length ≤ B) :
    run (keyP B) (kStore q (MultiTapeTM.frame a) c) 41 = encodeTuple [q,a] := by
  have hn : MultiTapeTM.frame a ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_frame] at this
  rw [keyP,run_seq,selectKey,run_ifBlank,if_neg (show kStore q (MultiTapeTM.frame a) c 2 ≠ [] from hn),
    run_rdN (by decide) (by decide) (by decide) a [] _ _ (by simp; rfl) rfl (by omega)]
  exact packKey _ _ _ _ rfl (by simp; rfl) rfl hq ha

theorem run_keyMachine (q : List Bool) (st : Option (List Bool)) (k B : ℕ)
    (hg : good k st) (hk : k ≤ B) (h : (encodeTuple [q,encodeKey st]).length ≤ B) :
    (keyMachine k B).run (encodeTuple [q,encodeKey st]) =
      (keys k st).map fun a => encodeTuple [q,a] := by
  have hl := h
  rw [PRFMAC.length_two] at hl
  rw [keyMachine,run_parseCM _ (by unfold Reserved keyRegs; decide) _ _ (key_lf _) (key_cf _)
    _ _ _ rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl) <;> omega) h]
  cases st with
  | none =>
    change (BitString.uniformList k).map _ = (BitString.uniformList k).map _
    apply Probability.PMF.map_congr_on_support
    intro a ha
    exact select_none q a B (by omega) ((BitString.length_of_mem_support_uniformList ha).le.trans hk)
  | some a =>
    change a.length = k at hg
    simp only [keys,PMF.pure_map]
    change (BitString.uniformList k).map (fun c => run (keyP B) (kStore q (MultiTapeTM.frame a) c) 41) = _
    simp only [select_some q a _ B (by omega) (by omega)]
    exact PMF.map_const _ _

theorem cost_keyMachine (k B : ℕ) : (keyMachine k B).cost ≤
    KM*(B+3*k+2*(8*(B+1)+2)+(8*(B+1)+6+2*(5*B+2))+4)^2 := by
  apply (cost_parseCM_le keyRegs k (key_lf B) (B+1) B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [keyP,selectKey,keyRegs,pcount,pcount_rdN,pcount_frmL]
  <;> omega

end Foundations.NMAC.Forward
