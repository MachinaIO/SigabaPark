import Definitions.Def_Foundations_HashSign_HLoops

/-!
# Hash-and-sign (Theorem 13.1): stage `A` of the closed handler machine of `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The closed handler machine of
`HashSignH.HandlerSpec` (`Def_Foundations_HashSign_HKits`) is
`A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z`. This file gives the tape programs of its first stage `A`
(42 tapes, input on `0`, output on `1`), on `encodeTuple [C, encH st]` with
`encH st = encodeTuple [[fl], Λ, pk, sk, L]` (`L = encLog log`):

1. `pA1` (parse, `rdN`): `C`, `[fl]`, `Λ`, `pk`, `sk`, `L` onto the tapes `3, 6, 7, 8, 9, 10`
   (`run_pA1`; the store `sA1`);
2. `pA2` (tests): `1^{|C|}` (`unyN`), the message test `|C| ∈ ls` (`lenTest`), the count
   `1^{|log|}` of the log entries (`cntN`) compared with `1^{cap}`, and the flags
   `bm = [fl ∧ |C| ∈ ls]` (sign), `ba = [bm ∧ |log| ≠ cap]` (append) (`run_pA2`; the store `sA2`);
3. `pA3` (output): `frame (encodeTuple [pwH, Λ, C]) ++ frame sk ++ frame C ++ frame ans₀ ++
   frame (encodeTuple [[true], Λ, pk, sk]) ++ frame L ++ frame bm ++ frame ba`, where
   `ans₀ = []` if the flag is up and `encodeTuple [pwP, encodeTuple [Λ, pk]]` (the input of the
   adversary) otherwise (`run_pA3`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHH

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.HashSignLoops

/-! ### Phase 1: parse -/

/-- Parse `C` (onto `3`), `es` (onto `5`), and its components onto `6 … 10`. -/
def pA1 (W : ℕ) : Prog 42 :=
  rdN 3 0 4 W ⨾ rdN 5 0 4 W ⨾ rdN 6 5 4 W ⨾ rdN 7 5 4 W ⨾ rdN 8 5 4 W ⨾ rdN 9 5 4 W ⨾
    rdN 10 5 4 W

/-- The store after phase 1. -/
def sA1 (C F Λ pk sk L : List Bool) : Store 42 := fun j =>
  if j = 3 then C else if j = 6 then F else if j = 7 then Λ else if j = 8 then pk
  else if j = 9 then sk else if j = 10 then L else []

theorem run_pA1 (W : ℕ) (C F Λ pk sk L : List Bool) (hC : C.length < W)
    (hE : (encodeTuple [F, Λ, pk, sk, L]).length < W) :
    run (pA1 W) (Function.update (inputStore 0 (encodeTuple [C, encodeTuple [F, Λ, pk, sk, L]]))
      2 []) = sA1 C F Λ pk sk L := by
  set es := encodeTuple [F, Λ, pk, sk, L] with hes
  have hl := hE
  rw [hes, GGM.length_encodeTuple'] at hl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
  simp only [pA1, run_seq]
  rw [run_rdN (o := 3) (x := 0) (d := 4) (by decide) (by decide) (by decide) C
    (MultiTapeTM.frame es) W _ (by simp [inputStore, encodeTuple_cons, encodeTuple_nil])
    (by simp [inputStore]) hC]
  rw [run_rdN (o := 5) (x := 0) (d := 4) (by decide) (by decide) (by decide) es [] W _
    (by simp) (by simp [inputStore]) hE]
  rw [run_rdN (o := 6) (x := 5) (d := 4) (by decide) (by decide) (by decide) F
    (encodeTuple [Λ, pk, sk, L]) W _ (by simp [inputStore, hes, encodeTuple_cons])
    (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 7) (x := 5) (d := 4) (by decide) (by decide) (by decide) Λ
    (encodeTuple [pk, sk, L]) W _ (by simp [encodeTuple_cons]) (by simp [inputStore])
    (by omega)]
  rw [run_rdN (o := 8) (x := 5) (d := 4) (by decide) (by decide) (by decide) pk
    (encodeTuple [sk, L]) W _ (by simp [encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 9) (x := 5) (d := 4) (by decide) (by decide) (by decide) sk
    (encodeTuple [L]) W _ (by simp [encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 10) (x := 5) (d := 4) (by decide) (by decide) (by decide) L
    [] W _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [inputStore]) (by omega)]
  funext j
  simp only [sA1, Function.update_apply, inputStore]
  fin_cases j <;> rfl

/-! ### Phase 2: the tests -/

/-- The message test, the count of the log entries, and the flags. -/
def pA2 (W cap : ℕ) (ls : List ℕ) : Prog 42 :=
  .prim (.copy 11 3) ⨾ unyN 12 11 W ⨾ lenTest 12 13 14 15 ls ⨾ .prim (.copy 16 10) ⨾
    cntN 17 18 16 4 W cap ⨾ NumberKit.emitW 19 (List.replicate cap true) ⨾ .prim (.eq 17 19 20) ⨾
    .ifBit 6 (.ifBit 15 (.prim (.snoc 21 true)) (Prog.nop 21)) (Prog.nop 21) ⨾
    .ifBit 21 (.ifBit 20 (Prog.nop 22) (.prim (.snoc 22 true))) (Prog.nop 22)

/-- A flag word. -/
def flW (b : Bool) : List Bool := if b then [true] else []

theorem hd_flW (b : Bool) : hd (flW b) = b := by cases b <;> rfl

/-- The store after phase 2. -/
def sA2 (C : List Bool) (fl : Bool) (Λ pk sk L : List Bool) (cap n : ℕ) (mt : Bool) :
    Store 42 := fun j =>
  if j = 3 then C else if j = 6 then [fl] else if j = 7 then Λ else if j = 8 then pk
  else if j = 9 then sk else if j = 10 then L
  else if j = 12 then List.replicate C.length true else if j = 15 then flW mt
  else if j = 17 then List.replicate n true else if j = 19 then List.replicate cap true
  else if j = 20 then [decide (n = cap)] else if j = 21 then flW (fl && mt)
  else if j = 22 then flW (fl && mt && !decide (n = cap)) else []

theorem rep_eq_rep (a b : ℕ) : (List.replicate a true = List.replicate b true) ↔ a = b := by
  constructor
  · intro h; have := congrArg List.length h; simpa using this
  · rintro rfl; rfl

theorem run_pA2 (W cap : ℕ) (ls : List ℕ) (C : List Bool) (fl : Bool) (Λ pk sk : List Bool)
    (ws : List (List Bool)) (hC : C.length ≤ W) (hn : ws.length ≤ cap)
    (hw : ∀ w ∈ ws, w.length < W) :
    run (pA2 W cap ls) (sA1 C [fl] Λ pk sk (encodeTuple ws)) =
      sA2 C fl Λ pk sk (encodeTuple ws) cap ws.length (decide (C.length ∈ ls)) := by
  simp only [pA2, run_seq, run_prim, Prim.apply]
  rw [run_unyN (o := 12) (x := 11) (by decide) W _ (by simp [Function.update_apply, sA1]; omega)]
  rw [run_lenTest (y := 12) (z := 13) (g := 14) (m := 15) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ls _ (by simp [Function.update_apply, sA1])
    (by simp [Function.update_apply, sA1])]
  rw [run_cntN (c := 17) (e := 18) (x := 16) (d := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) W cap ws _ (by simp [Function.update_apply, sA1]) hn hw
    (by simp [Function.update_apply, sA1]) (by simp [Function.update_apply, sA1])]
  rw [NumberKit.run_emitW]
  have hm : (∃ l ∈ ls, List.replicate C.length true = List.replicate l true) ↔ C.length ∈ ls := by
    simp [rep_eq_rep]
  funext j
  simp only [run_ifBit, run_prim, Prim.apply, run_nop, Function.update_apply, sA1, sA2]
  cases fl <;> by_cases hc : C.length ∈ ls <;> by_cases hk : ws.length = cap <;>
    simp [hd, hc, hk, hm, flW, rep_eq_rep, sA1] <;> fin_cases j <;> simp [rep_eq_rep, hk, sA1]

/-! ### Phase 3: the output -/

/-- The output of stage `A`. -/
def pA3 (pwH pwP : List Bool) (W F : ℕ) : Prog 42 :=
  NumberKit.emitW 30 (MultiTapeTM.frame pwH) ⨾ .prim (.copy 23 7) ⨾ frmN 30 23 W ⨾
    .prim (.copy 24 3) ⨾ frmN 30 24 W ⨾ frmN 1 30 F ⨾
    .prim (.copy 25 9) ⨾ frmN 1 25 W ⨾ frmN 1 3 W ⨾
    .ifBit 6 (Prog.nop 31) (NumberKit.emitW 31 (MultiTapeTM.frame pwP) ⨾ .prim (.copy 26 7) ⨾
      frmN 32 26 W ⨾ .prim (.copy 27 8) ⨾ frmN 32 27 W ⨾ frmN 31 32 F) ⨾ frmN 1 31 F ⨾
    NumberKit.emitW 33 (MultiTapeTM.frame [true]) ⨾ frmN 33 7 W ⨾ frmN 33 8 W ⨾ frmN 33 9 W ⨾
    frmN 1 33 F ⨾ frmN 1 10 F ⨾ frmN 1 21 W ⨾ frmN 1 22 W

/-- The answer prepared by stage `A`: the input of the adversary if the flag is down. -/
def ans0 (pwP : List Bool) (fl : Bool) (Λ pk : List Bool) : List Bool :=
  if fl then [] else encodeTuple [pwP, encodeTuple [Λ, pk]]

/-- **The output of stage `A`.** -/
def outA (pwH pwP C : List Bool) (fl : Bool) (Λ pk sk L : List Bool) (bm ba : Bool) :
    List Bool :=
  encodeTuple [encodeTuple [pwH, Λ, C], sk, C, ans0 pwP fl Λ pk, encodeTuple [[true], Λ, pk, sk],
    L, flW bm, flW ba]

theorem length_flW (b : Bool) : (flW b).length ≤ 1 := by cases b <;> simp [flW]

theorem run_pA3 (pwH pwP : List Bool) (W F : ℕ) (C : List Bool) (fl : Bool)
    (Λ pk sk L : List Bool) (cap n : ℕ) (mt : Bool) (hW : 1 ≤ W) (hC : C.length ≤ W)
    (hΛ : Λ.length ≤ W) (hpk : pk.length ≤ W) (hsk : sk.length ≤ W) (hL : L.length ≤ F)
    (h1 : (encodeTuple [pwH, Λ, C]).length ≤ F) (h2 : (encodeTuple [pwP, encodeTuple [Λ, pk]]).length ≤ F)
    (h3 : (encodeTuple [Λ, pk]).length ≤ F) (h4 : (encodeTuple [[true], Λ, pk, sk]).length ≤ F) :
    run (pA3 pwH pwP W F) (sA2 C fl Λ pk sk L cap n mt) 1 =
      outA pwH pwP C fl Λ pk sk L (fl && mt) (fl && mt && !decide (n = cap)) := by
  have f1 := length_flW (fl && mt)
  have f2 := length_flW (fl && mt && !decide (n = cap))
  have f3 := length_flW mt
  have f4 := length_flW (mt && !decide (n = cap))
  have f5 := length_flW false
  simp only [pA3, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
  rw [run_frmN (o := 30) (a := 23) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
  rw [run_frmN (o := 30) (a := 24) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
  rw [run_frmN (o := 1) (a := 30) (by decide) F _ (by
    simp [Function.update_apply, sA2]; simp [encodeTuple_cons, encodeTuple_nil] at h1; exact h1)]
  rw [run_frmN (o := 1) (a := 25) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
  rw [run_frmN (o := 1) (a := 3) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
  cases fl
  · simp only [run_ifBit, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
    rw [if_neg (by simp [Function.update_apply, sA2, hd])]
    rw [run_frmN (o := 32) (a := 26) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 32) (a := 27) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 31) (a := 32) (by decide) F _ (by
      simp [Function.update_apply, sA2]; simp [encodeTuple_cons, encodeTuple_nil] at h3; exact h3)]
    rw [run_frmN (o := 1) (a := 31) (by decide) F _ (by
      simp [Function.update_apply, sA2]; simp [encodeTuple_cons, encodeTuple_nil] at h2; exact h2)]
    rw [run_frmN (o := 33) (a := 7) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 33) (a := 8) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 33) (a := 9) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 33) (by decide) F _ (by
      simp [Function.update_apply, sA2]; simp [encodeTuple_cons, encodeTuple_nil] at h4; exact h4)]
    rw [run_frmN (o := 1) (a := 10) (by decide) F _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 21) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 22) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    simp [Function.update_apply, sA2, outA, ans0, encodeTuple_cons, encodeTuple_nil]
  · simp only [run_ifBit, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
    rw [if_pos (by simp [Function.update_apply, sA2, hd])]
    simp only [run_nop]
    rw [run_frmN (o := 1) (a := 31) (by decide) F _ (by simp [Function.update_apply, sA2])]
    rw [run_frmN (o := 33) (a := 7) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 33) (a := 8) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 33) (a := 9) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 33) (by decide) F _ (by
      simp [Function.update_apply, sA2]; simp [encodeTuple_cons, encodeTuple_nil] at h4; exact h4)]
    rw [run_frmN (o := 1) (a := 10) (by decide) F _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 21) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    rw [run_frmN (o := 1) (a := 22) (by decide) W _ (by simp [Function.update_apply, sA2]; omega)]
    simp [Function.update_apply, sA2, outA, ans0, encodeTuple_cons, encodeTuple_nil]

end Foundations.HashSignHH
