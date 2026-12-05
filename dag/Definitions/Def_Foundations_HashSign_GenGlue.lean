import Definitions.Def_Foundations_HashSign_Glue

/-!
# Hash-and-sign: the glue programs of `G'`

Boneh–Shoup (v0.6), Section 13.2: `G'` draws `Λ ←R P` and `(pk, sk) ←R G` and outputs
`((Λ, pk), (Λ, sk))` (`HashSign.keyGenLaw`). The machine of `G'` is `A ⨟ ⟨P⟩ ⨟ K ⨟ ⟨G⟩ ⨟ Z`;
this file proves the laws of its glue programs:

* `out_AG` (stage `A`): output the constant word `frame (frame pwH) ++ frame (frame pwS)` (the
  inputs of `P` and `G`);
* `out_KG` (stage `K`): on `frame w ++ frame v`, output `frame v ++ frame (dec1 w)`;
* `out_ZG` (stage `Z`): on `frame w ++ frame Λ`, parse `w` as a pair `(pk, sk)` (encrypt-then-MAC's
  `pairP`; `pk = sk = []` if `w` encodes no pair, as `decodeTuple 2`) and output
  `encodeTuple [encodeTuple [Λ, pk], encodeTuple [Λ, sk]]` (`pairOf`, `pairOf_eq`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

/-! ### Stage `A` of `G'` -/

/-- Output the constant word `C`. -/
def postAG (C : List Bool) : Prog 42 := emitW 1 C

theorem out_AG (C x u : List Bool) :
    run (postAG C) (run coreT (run (Prog.nop 0) (Function.update (inputStore 0 x) 2 u))) 1 = C := by
  simp [postAG, coreT, run_nop, run_emitW, inputStore, Function.update_apply]

/-! ### Stage `K` of `G'` -/

/-- Output `frame v ++ frame (dec1 w)` (`v` the frame left on tape `0`). -/
def postKG (N nn : ℕ) : Prog 42 := moveN 1 0 nn ⨾ frmN 1 22 N

theorem out_KG (w v u : List Bool) (N nn : ℕ) (hw : w.length < N)
    (hv : (MultiTapeTM.frame v).length ≤ nn) :
    run (postKG N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame v)) 2 u))) 1 =
      MultiTapeTM.frame v ++ MultiTapeTM.frame (StreamCipher.dec1 w) := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame w ++ MultiTapeTM.frame v))
    2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N w (MultiTapeTM.frame v) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  rw [coreT, run_nop]
  simp only [postKG, run_seq]
  rw [run_moveN (o := 1) (x := 0) (by decide)]
  rw [run_frmN (o := 1) (a := 22) (by decide) N _ (by
    simp [Function.update_apply, z22]; exact (length_dec1_le w).trans hw.le)]
  simp [Function.update_apply, e1, z0, z22, List.take_of_length_le hv]

/-! ### Stage `Z` of `G'` -/

/-- The components of a pair word (`[]`, `[]` if the word encodes no pair). -/
noncomputable def pairOf (w : List Bool) : List Bool × List Bool :=
  ((decodeTuple 2 w).getD 0 [], (decodeTuple 2 w).getD 1 [])

theorem pairOf_frame (c t : List Bool) :
    pairOf (MultiTapeTM.frame c ++ MultiTapeTM.frame t) = (c, t) := by
  have h : MultiTapeTM.frame c ++ MultiTapeTM.frame t = encodeTuple [c, t] := by
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [pairOf, h, show (2 : ℕ) = [c, t].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem pairOf_none (w : List Bool) (h : ∀ c t, w ≠ MultiTapeTM.frame c ++ MultiTapeTM.frame t) :
    pairOf w = ([], []) := by
  unfold pairOf decodeTuple
  rw [dif_neg]
  · rfl
  · rintro ⟨xs, hl, he⟩
    match xs, hl with
    | [c, t], _ =>
      exact h c t (by rw [← he]; simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil])

/-- Read `w` (onto `14`) and `Λ` (onto `28`); parse `w` (`pairP`); clear the components unless
the flag `23` is raised; copy `Λ` onto `29`. -/
def setupZG (N : ℕ) : Prog 42 :=
  rdN 14 0 21 N ⨾ rdN 28 0 27 N ⨾ EtMM.pairP N ⨾
    .ifBit 23 (Prog.nop 16) (.prim (.clear 16) ⨾ .prim (.clear 17)) ⨾ .prim (.copy 29 28)

/-- Output `encodeTuple [encodeTuple [Λ, pk], encodeTuple [Λ, sk]]`. -/
def postZG (N nn : ℕ) : Prog 42 :=
  frmN 30 28 N ⨾ frmN 30 16 N ⨾ frmN 31 29 N ⨾ frmN 31 17 N ⨾ frmN 1 30 nn ⨾ frmN 1 31 nn

theorem run_setupZG (w Λ u : List Bool) (N : ℕ) (hw : w.length < N) (hΛ : Λ.length < N) :
    let s := run (setupZG N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u)
    s 1 = [] ∧ s 28 = Λ ∧ s 29 = Λ ∧ s 30 = [] ∧ s 31 = [] ∧ s 16 = (pairOf w).1 ∧
      s 17 = (pairOf w).2 := by
  intro s
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ))
    2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  simp only [s, setupZG, run_seq]
  rw [← hs0, run_rdN (o := 14) (x := 0) (d := 21) (by decide) (by decide) (by decide) w
    (MultiTapeTM.frame Λ) N s0 (by simp [hs0, inputStore]) (hb0 21 (by decide) (by decide)) hw]
  set s1 := Function.update (Function.update s0 14 (s0 14 ++ w)) 0 (MultiTapeTM.frame Λ) with hs1
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) Λ [] N s1
    (by simp [hs1]) (by simp [hs1, hb0 27 (by decide) (by decide)]) hΛ]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ Λ)) 0 [] with hs2
  have e14 : s2 14 = w := by simp [hs2, hs1, hb0 14 (by decide) (by decide)]
  obtain ⟨l16, l17, f23, hpair⟩ := EtMM.run_pairP N s2
    (by simp [hs2, hs1, hb0 16 (by decide) (by decide)])
    (by simp [hs2, hs1, hb0 17 (by decide) (by decide)])
    (by simp [hs2, hs1, hb0 21 (by decide) (by decide)])
    (by simp [hs2, hs1, hb0 22 (by decide) (by decide)])
  set s3 := run (EtMM.pairP N) s2 with hs3
  have hpres : ∀ j : Fin 42, j ≠ 15 → j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 20 → j ≠ 21 → j ≠ 22 →
      j ≠ 23 → s3 j = s2 j := fun j a b c d e f g h =>
    run_of_preserves _ (EtMM.lf_pairP N) (EtMM.pairP_preserves a b c d e f g h N) s2
  have e28 : s3 28 = Λ := by
    rw [hpres 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp [hs2, hs1, hb0 28 (by decide) (by decide)]
  have eo : ∀ j : Fin 42, j = 1 ∨ j = 29 ∨ j = 30 ∨ j = 31 → s3 j = [] := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl <;>
    · rw [hpres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      simp [hs2, hs1, hb0 1 (by decide) (by decide), hb0 29 (by decide) (by decide),
        hb0 30 (by decide) (by decide), hb0 31 (by decide) (by decide)]
  rw [e14] at f23 hpair
  -- the parse is `pairOf w`
  have hp : (if hd (s3 23) = true then s3 16 else []) = (pairOf w).1 ∧
      (if hd (s3 23) = true then s3 17 else []) = (pairOf w).2 := by
    by_cases hf : w = MultiTapeTM.frame (s3 16) ++ MultiTapeTM.frame (s3 17)
    · have : hd (s3 23) = true := by rw [f23]; simp [hd, hf]
      rw [if_pos this, if_pos this, hf, pairOf_frame]
      exact ⟨rfl, rfl⟩
    · have : ¬ hd (s3 23) = true := by rw [f23]; simp [hd, hf]
      rw [if_neg this, if_neg this, pairOf_none w]
      · exact ⟨rfl, rfl⟩
      · intro c t hct
        have hl : (MultiTapeTM.frame c ++ MultiTapeTM.frame t).length < N := by rw [← hct]; exact hw
        have hcl : c.length < N := by
          simp only [List.length_append, Prog.length_frame] at hl; omega
        have htl : t.length < N := by
          simp only [List.length_append, Prog.length_frame] at hl; omega
        obtain ⟨h16, h17⟩ := hpair c t hct hcl htl
        exact hf (by rw [h16, h17]; exact hct)
  rw [run_ifBit]
  by_cases hf : hd (s3 23) = true
  · rw [if_pos hf, run_nop, run_prim]
    rw [if_pos hf, if_pos hf] at hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Prim.apply, Function.update_apply, e28, eo 1 (by simp), eo 30 (by simp),
        eo 31 (by simp), hp.1, hp.2]
  · rw [if_neg hf, run_seq, run_prim, run_prim, run_prim]
    rw [if_neg hf, if_neg hf] at hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Prim.apply, Function.update_apply, e28, eo 1 (by simp), eo 30 (by simp),
        eo 31 (by simp), ← hp.1, ← hp.2]

/-- **Stage `Z` of `G'`**. -/
theorem out_ZG (w Λ u : List Bool) (N nn : ℕ) (hw : w.length < N) (hΛ : Λ.length < N)
    (hC : (encodeTuple [Λ, w]).length ≤ nn) :
    run (postZG N nn) (run coreT (run (setupZG N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u))) 1 =
      encodeTuple [encodeTuple [Λ, (pairOf w).1], encodeTuple [Λ, (pairOf w).2]] := by
  obtain ⟨e1, e28, e29, e30, e31, e16, e17⟩ := run_setupZG w Λ u N hw hΛ
  set s1 := run (setupZG N) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u) with hs1
  -- the components are no longer than `w`
  have hpl : (pairOf w).1.length + (pairOf w).2.length ≤ w.length := by
    by_cases h : ∃ c t, w = MultiTapeTM.frame c ++ MultiTapeTM.frame t
    · obtain ⟨c, t, rfl⟩ := h
      rw [pairOf_frame]; simp only [List.length_append, Prog.length_frame]; omega
    · push_neg at h
      rw [pairOf_none w h]; simp
  rw [len_tuple2] at hC
  rw [coreT, run_nop]
  simp only [postZG, run_seq]
  rw [run_frmN (o := 30) (a := 28) (by decide) N s1 (by rw [e28]; omega)]
  rw [run_frmN (o := 30) (a := 16) (by decide) N _ (by
    simp [Function.update_apply, e16]; omega)]
  rw [run_frmN (o := 31) (a := 29) (by decide) N _ (by
    simp [Function.update_apply, e29]; omega)]
  rw [run_frmN (o := 31) (a := 17) (by decide) N _ (by
    simp [Function.update_apply, e17]; omega)]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn _ (by
    simp [Function.update_apply, e30, e28, e16, Prog.length_frame]; omega)]
  rw [run_frmN (o := 1) (a := 31) (by decide) nn _ (by
    simp [Function.update_apply, e31, e29, e17, Prog.length_frame]; omega)]
  simp [Function.update_apply, e1, e28, e29, e30, e31, e16, e17, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil]

/-! ### Shapes -/

theorem shapeAG (C : List Bool) : SchnorrM.Shape 0 (Prog.nop (0 : Fin 42)) coreT (postAG C)
    (3 * 0 + 1 + pcount (Prog.nop (0 : Fin 42))) (pcount (postAG C)) :=
  shapeT trivial (EtMM.cf_nop _) (lf_emitW' _ _) (cf_emitW _ _)

theorem lf_postKG (N nn : ℕ) : (postKG N nn).LoopFree := ⟨lf_moveN _ _ _, lf_frmN _ _ _⟩
theorem cf_postKG (N nn : ℕ) : (postKG N nn).CoinFree :=
  cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_frmN _ _ _)
theorem shapeKG (N nn : ℕ) : SchnorrM.Shape 0 (setupZ N) coreT (postKG N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postKG N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postKG N nn) (cf_postKG N nn)

theorem lf_setupZG (N : ℕ) : (setupZG N).LoopFree :=
  ⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, EtMM.lf_pairP N, ⟨trivial, trivial, trivial⟩, trivial⟩
theorem cf_setupZG (N : ℕ) : (setupZG N).CoinFree :=
  cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _) (cf_seq (EtMM.cf_pairP N)
    (cf_seq (EtMM.cf_ifBit (EtMM.cf_nop _) (cf_seq (cf_prim _) (cf_prim _))) (cf_prim _))))
theorem lf_postZG (N nn : ℕ) : (postZG N nn).LoopFree :=
  ⟨lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postZG (N nn : ℕ) : (postZG N nn).CoinFree :=
  cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
    (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _)))))
theorem shapeZG (N nn : ℕ) : SchnorrM.Shape 0 (setupZG N) coreT (postZG N nn)
    (3 * 0 + 1 + pcount (setupZG N)) (pcount (postZG N nn)) :=
  shapeT (lf_setupZG N) (cf_setupZG N) (lf_postZG N nn) (cf_postZG N nn)

end Foundations.HashSignM
