import Definitions.Def_Foundations_HashSign_HHA

/-!
# Hash-and-sign (Theorem 13.1): stages `K` and `Z` of the closed handler machine of `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The closed handler machine
`A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z` of `HashSignH.HandlerSpec` (stage `A`: `Def_Foundations_HashSign_HHA`).

* `K` (`EtMM.setupKE`, `postKH`): on `frame w_H ++ frame sk ++ R`, with `h = dec1 w_H`, output
  `frame (encodeTuple [pwS, sk, h]) ++ frame h ++ R` (`out_KH`: encrypt-then-MAC's glue `postKE`
  followed by `moveN`, which carries the rest `R` along);
* `Z` (`setupZH`, `postZH`): on
  `frame w_S ++ frame h ++ frame C ++ frame a₀ ++ frame P ++ frame L ++ frame bm ++ frame ba`, with
  `σ = dec1 w_S`, output `frame (bm ? σ : a₀) ++ frame (P ++ frame L')` with
  `L' = L ++ frame (encodeTuple [C, h])` if `ba` and `L' = L` otherwise (`out_ZH`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHH

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.HashSignLoops

/-! ### Stage `K` -/

/-- Output `frame (encodeTuple [pw, sk, h]) ++ frame h`, then the rest of the input. -/
def postKH (pw : List Bool) (W F : ℕ) : Prog 42 := EtMM.postKE pw W F ⨾ NumberKit.moveN 1 0 F

theorem out_KH (pw we km R u : List Bool) (W F : ℕ) (hw : we.length < W) (hm : km.length < W)
    (hC : (encodeTuple [pw, km, StreamCipher.dec1 we]).length ≤ F) (hR : R.length ≤ F) :
    run (postKH pw W F) (run ElG.coreT (run (EtMM.setupKE W) (Function.update (inputStore 0
      (MultiTapeTM.frame we ++ MultiTapeTM.frame km ++ R)) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, km, StreamCipher.dec1 we]) ++
        MultiTapeTM.frame (StreamCipher.dec1 we) ++ R := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame we ++ MultiTapeTM.frame km ++ R)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := ElG.run_setupZ W we (MultiTapeTM.frame km ++ R) s0
    (by simp [hs0, inputStore, List.append_assoc])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (ElG.setupZ W) s0 with hs1
  have hdl := (length_dec1_le we).trans hw.le
  have e28 : s1 28 = [] := by rw [zo 28 (by decide) (by decide)]; exact hb0 28 (by decide) (by decide)
  have e27 : s1 27 = [] := by rw [zo 27 (by decide) (by decide)]; exact hb0 27 (by decide) (by decide)
  have e30 : s1 30 = [] := by rw [zo 30 (by decide) (by decide)]; exact hb0 30 (by decide) (by decide)
  have e31 : s1 31 = [] := by rw [zo 31 (by decide) (by decide)]; exact hb0 31 (by decide) (by decide)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  rw [EtMM.setupKE, run_seq, ← hs1, ElG.coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) km R W s1
    (by rw [z0]) e27 hm]
  simp only [postKH, EtMM.postKE, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
  rw [run_frmN (o := 30) (a := 28) (by decide) W _ (by simp [Function.update_apply, e28]; omega)]
  rw [run_frmN (o := 30) (a := 22) (by decide) W _ (by simp [Function.update_apply, z22]; omega)]
  have hC' := hC
  simp only [encodeTuple_cons, encodeTuple_nil, List.append_nil, List.length_append,
    Prog.length_frame] at hC'
  rw [run_frmN (o := 1) (a := 30) (by decide) F _ (by
    simp [Function.update_apply, e28, e30, z22, encodeTuple_cons, encodeTuple_nil]; omega)]
  rw [run_frmN (o := 1) (a := 31) (by decide) W _ (by simp [Function.update_apply, z22]; omega)]
  rw [NumberKit.run_moveN (o := 1) (x := 0) (by decide)]
  simp [Function.update_apply, e1, e28, e30, e31, z22, List.take_of_length_le hR,
    encodeTuple_cons, encodeTuple_nil]

theorem lf_postKH (pw : List Bool) (W F : ℕ) : (postKH pw W F).LoopFree :=
  ⟨EtMM.lf_postKE pw W F, ElG.lf_moveN _ _ _⟩
theorem cf_postKH (pw : List Bool) (W F : ℕ) : (postKH pw W F).CoinFree :=
  SchnorrM.SchnorrImpl.cf_seq (EtMM.cf_postKE pw W F) (NumberKit.coinFree_moveN _ _ _)
theorem shapeKH (pw : List Bool) (W F : ℕ) : SchnorrM.Shape 0 (EtMM.setupKE W) ElG.coreT
    (postKH pw W F) (3 * 0 + 1 + pcount (EtMM.setupKE W)) (pcount (postKH pw W F)) :=
  ElG.shapeT (EtMM.lf_setupKE W) (EtMM.cf_setupKE W) (lf_postKH pw W F) (cf_postKH pw W F)

/-! ### Stage `Z` -/

/-- Decode `σ` (onto `22`) and read `h, C, a₀, P, L, bm, ba` onto `3, 5, 6, 7, 8, 9, 10`. -/
def setupZH (W F : ℕ) : Prog 42 :=
  ElG.setupZ W ⨾ rdN 3 0 4 W ⨾ rdN 5 0 4 W ⨾ rdN 6 0 4 F ⨾ rdN 7 0 4 F ⨾ rdN 8 0 4 F ⨾
    rdN 9 0 4 W ⨾ rdN 10 0 4 W

/-- Output `frame (bm ? σ : a₀) ++ frame (P ++ frame L')`. -/
def postZH (W F : ℕ) : Prog 42 :=
  .ifBit 9 (.prim (.copy 11 22)) (.prim (.copy 11 6)) ⨾ frmN 1 11 F ⨾
    .ifBit 10 (frmN 12 5 W ⨾ frmN 12 3 W ⨾ frmN 8 12 F) (Prog.nop 8) ⨾ frmN 7 8 F ⨾ frmN 1 7 F

/-- The output of stage `Z`. -/
noncomputable def outZ (ws h C a0 P L : List Bool) (bm ba : Bool) : List Bool :=
  MultiTapeTM.frame (if bm then StreamCipher.dec1 ws else a0) ++
    MultiTapeTM.frame (P ++ MultiTapeTM.frame
      (if ba then L ++ MultiTapeTM.frame (encodeTuple [C, h]) else L))

theorem out_ZH (ws h C a0 P L u : List Bool) (bm ba : Bool) (W F : ℕ) (hw : ws.length < W)
    (hh : h.length < W) (hC : C.length < W) (ha : a0.length < F) (hP : P.length < F)
    (hL : L.length + 2 * (encodeTuple [C, h]).length + 1 ≤ F) (hW : 1 < W)
    (hPL : P.length + 2 * (L.length + 2 * (encodeTuple [C, h]).length + 1) + 1 ≤ F)
    (hwF : W ≤ F) :
    run (postZH W F) (run ElG.coreT (run (setupZH W F) (Function.update (inputStore 0
      (MultiTapeTM.frame ws ++ encodeTuple [h, C, a0, P, L, flW bm, flW ba])) 2 u))) 1 =
      outZ ws h C a0 P L bm ba := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame ws ++ encodeTuple [h, C, a0, P, L, flW bm, flW ba])) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := ElG.run_setupZ W ws (encodeTuple [h, C, a0, P, L, flW bm, flW ba]) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (ElG.setupZ W) s0 with hs1
  have eo : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → (j.val < 20 ∨ 26 < j.val) → s1 j = [] := by
    intro j a b c; rw [zo j a c]; exact hb0 j a b
  have hdl := (length_dec1_le ws).trans hw.le
  have f1 := length_flW bm
  have f2 := length_flW ba
  rw [setupZH]
  simp only [run_seq]
  rw [← hs1]
  rw [run_rdN (o := 3) (x := 0) (d := 4) (by decide) (by decide) (by decide) h
    (encodeTuple [C, a0, P, L, flW bm, flW ba]) W s1 (by rw [z0, encodeTuple_cons])
    (eo 4 (by decide) (by decide) (by decide)) hh]
  rw [run_rdN (o := 5) (x := 0) (d := 4) (by decide) (by decide) (by decide) C
    (encodeTuple [a0, P, L, flW bm, flW ba]) W _ (by simp [encodeTuple_cons])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) hC]
  rw [run_rdN (o := 6) (x := 0) (d := 4) (by decide) (by decide) (by decide) a0
    (encodeTuple [P, L, flW bm, flW ba]) F _ (by simp [encodeTuple_cons])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) ha]
  rw [run_rdN (o := 7) (x := 0) (d := 4) (by decide) (by decide) (by decide) P
    (encodeTuple [L, flW bm, flW ba]) F _ (by simp [encodeTuple_cons])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) hP]
  rw [run_rdN (o := 8) (x := 0) (d := 4) (by decide) (by decide) (by decide) L
    (encodeTuple [flW bm, flW ba]) F _ (by simp [encodeTuple_cons])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) (by omega)]
  rw [run_rdN (o := 9) (x := 0) (d := 4) (by decide) (by decide) (by decide) (flW bm)
    (encodeTuple [flW ba]) W _ (by simp [encodeTuple_cons])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) (by omega)]
  rw [run_rdN (o := 10) (x := 0) (d := 4) (by decide) (by decide) (by decide) (flW ba)
    [] W _ (by simp [encodeTuple_cons, encodeTuple_nil])
    (by simp [eo 4 (by decide) (by decide) (by decide)]) (by omega)]
  have e1 := eo 1 (by decide) (by decide) (by decide)
  have e3 := eo 3 (by decide) (by decide) (by decide)
  have e5 := eo 5 (by decide) (by decide) (by decide)
  have e6 := eo 6 (by decide) (by decide) (by decide)
  have e7 := eo 7 (by decide) (by decide) (by decide)
  have e8 := eo 8 (by decide) (by decide) (by decide)
  have e9 := eo 9 (by decide) (by decide) (by decide)
  have e10 := eo 10 (by decide) (by decide) (by decide)
  have e11 := eo 11 (by decide) (by decide) (by decide)
  have e12 := eo 12 (by decide) (by decide) (by decide)
  rw [ElG.coreT, run_nop]
  simp only [postZH, run_seq]
  have hcl : (encodeTuple [C, h]).length = 2 * C.length + 2 * h.length + 2 := ElG.len_tuple2 C h
  cases bm <;> cases ba
  all_goals
    rw [run_ifBit (9 : Fin 42)]
    first
    | (rw [if_pos]; rotate_left; · simp [Function.update_apply, e9, hd, flW])
    | (rw [if_neg]; rotate_left; · simp [Function.update_apply, e9, hd, flW])
    simp only [run_prim, Prim.apply]
    rw [run_frmN (o := 1) (a := 11) (by decide) F _ (by
      simp [Function.update_apply, e11, e6, z22]; omega)]
    rw [run_ifBit (10 : Fin 42)]
    first
    | (rw [if_pos]; rotate_left; · simp [Function.update_apply, e10, hd, flW])
    | (rw [if_neg]; rotate_left; · simp [Function.update_apply, e10, hd, flW])
    try simp only [run_seq, run_nop]
    try rw [run_frmN (o := 12) (a := 5) (by decide) W _ (by
      simp [Function.update_apply, e5]; omega)]
    try rw [run_frmN (o := 12) (a := 3) (by decide) W _ (by
      simp [Function.update_apply, e3]; omega)]
    try rw [run_frmN (o := 8) (a := 12) (by decide) F _ (by
      simp [Function.update_apply, e12, e8, e3, e5, ElG.len_tuple2, Prog.length_frame] at hL ⊢; omega)]
    rw [run_frmN (o := 7) (a := 8) (by decide) F _ (by
      simp [Function.update_apply, e12, e8, e3, e5, ElG.len_tuple2, Prog.length_frame] at hL ⊢; omega)]
    rw [run_frmN (o := 1) (a := 7) (by decide) F _ (by
      simp [Function.update_apply, e12, e8, e7, e3, e5, ElG.len_tuple2, Prog.length_frame] at hPL ⊢; omega)]
    simp [Function.update_apply, outZ, e1, e3, e5, e6, e7, e8, e11, e12, z22, flW,
      encodeTuple_cons, encodeTuple_nil]

/-! ### Shapes -/

theorem lf_pA (W cap : ℕ) (ls : List ℕ) : (pA1 W ⨾ pA2 W cap ls).LoopFree := by
  have := lf_unyN (12 : Fin 42) 11 W
  have := lf_lenTest (12 : Fin 42) 13 14 15 ls
  have := lf_cntN (17 : Fin 42) 18 16 4 W cap
  have := DHM.lf_emitW (19 : Fin 42) (List.replicate cap true)
  have := fun (o x d : Fin 42) => lf_rdN o x d W
  simp_all [pA1, pA2, Prog.LoopFree, Prog.nop]

theorem cf_pA (W cap : ℕ) (ls : List ℕ) : (pA1 W ⨾ pA2 W cap ls).CoinFree := by
  have := cf_unyN (12 : Fin 42) 11 W
  have := cf_lenTest (12 : Fin 42) 13 14 15 ls
  have := cf_cntN (17 : Fin 42) 18 16 4 W cap
  have := cf_emitW' (19 : Fin 42) (List.replicate cap true)
  have := fun (o x d : Fin 42) => cf_rdN' o x d W
  simp_all [pA1, pA2, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem lf_pA3 (pwH pwP : List Bool) (W F : ℕ) : (pA3 pwH pwP W F).LoopFree := by
  have := fun (o : Fin 42) (C : List Bool) => DHM.lf_emitW o C
  have := fun (o a : Fin 42) => lf_frmN o a W
  have := fun (o a : Fin 42) => lf_frmN o a F
  simp_all [pA3, Prog.LoopFree, Prog.nop]

theorem cf_pA3 (pwH pwP : List Bool) (W F : ℕ) : (pA3 pwH pwP W F).CoinFree := by
  have := fun (o : Fin 42) (C : List Bool) => cf_emitW' o C
  have := fun (o a : Fin 42) => cf_frmN o a W
  have := fun (o a : Fin 42) => cf_frmN o a F
  simp_all [pA3, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem shapeA (pwH pwP : List Bool) (W cap F : ℕ) (ls : List ℕ) :
    SchnorrM.Shape 0 (pA1 W ⨾ pA2 W cap ls) ElG.coreT (pA3 pwH pwP W F)
      (3 * 0 + 1 + pcount (pA1 W ⨾ pA2 W cap ls)) (pcount (pA3 pwH pwP W F)) :=
  ElG.shapeT (lf_pA W cap ls) (cf_pA W cap ls) (lf_pA3 pwH pwP W F) (cf_pA3 pwH pwP W F)

theorem lf_setupZH (W F : ℕ) : (setupZH W F).LoopFree := by
  have := ElG.lf_setupZ W
  have := fun (o x d : Fin 42) => lf_rdN o x d W
  have := fun (o x d : Fin 42) => lf_rdN o x d F
  simp_all [setupZH, Prog.LoopFree]

theorem cf_setupZH (W F : ℕ) : (setupZH W F).CoinFree := by
  have := ElG.cf_setupZ W
  have := fun (o x d : Fin 42) => cf_rdN' o x d W
  have := fun (o x d : Fin 42) => cf_rdN' o x d F
  simp_all [setupZH, Prog.CoinFree, Prog.coinFreeB]

theorem lf_postZH (W F : ℕ) : (postZH W F).LoopFree := by
  have := fun (o a : Fin 42) => lf_frmN o a W
  have := fun (o a : Fin 42) => lf_frmN o a F
  simp_all [postZH, Prog.LoopFree, Prog.nop]

theorem cf_postZH (W F : ℕ) : (postZH W F).CoinFree := by
  have := fun (o a : Fin 42) => cf_frmN o a W
  have := fun (o a : Fin 42) => cf_frmN o a F
  simp_all [postZH, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem shapeZH (W F : ℕ) : SchnorrM.Shape 0 (setupZH W F) ElG.coreT (postZH W F)
    (3 * 0 + 1 + pcount (setupZH W F)) (pcount (postZH W F)) :=
  ElG.shapeT (lf_setupZH W F) (cf_setupZH W F) (lf_postZH W F) (cf_postZH W F)

end Foundations.HashSignHH
