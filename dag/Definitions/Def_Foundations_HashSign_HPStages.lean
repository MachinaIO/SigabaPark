import Definitions.Def_Foundations_HashSign_HPScan
import Definitions.Def_Foundations_HashSign_HHKZ

/-!
# Hash-and-sign (Theorem 13.1): the stages of the post-processing machine of `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The post-processing machine of
`HashSignH.PostSpec` (`Def_Foundations_HashSign_HKits`) is `U ⨟ A ⨟ ⟨H⟩ ⨟ Z`; this file gives the
tape programs of its 42-tape glue stages and their laws:

* `U` (`progU`, `out_U`): on `pairOut o u = o ++ false :: true :: dbl u`, output
  `frame o ++ frame u` (reverse the input, undouble the bits of `u` up to the separator `[true, false]`
  (`ddN`), reverse the rest);
* `A` (`setupZG` of `G'` followed by `rdN`s, `postAQ`; `out_AQ`): on `frame o ++ frame (encH st)`,
  with `m = (pairOf o).1` the first component of `o`, output
  `frame (encodeTuple [pwH, Λ, m]) ++ frame m ++ frame L` (`L = encLog log`);
* `Z` (`setupZQ`, `postZQ`; `out_ZQ`): on `frame w_H ++ frame m ++ frame L`, with `h = dec1 w_H`,
  scan the log (`scanN`) and output `encodeTuple [mᵢ, m]` for the first entry with `hᵢ = h` and
  `mᵢ ≠ m`, the empty word if there is none.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHQ

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.HashSignLoops Foundations.HashSignM SigabaNeo.Inline

/-! ### Stage `U` -/

/-- Undo the pairing of the inlined machine's output. -/
def progU (k : ℕ) : Prog 42 :=
  revN 3 0 k ⨾ ddN 5 6 7 8 9 3 k ⨾ revN 10 3 k ⨾ frmN 1 10 k ⨾ frmN 1 5 k

theorem rev_pairOut (o u : List Bool) :
    (pairOut o u).reverse = dbl u.reverse ++ true :: false :: o.reverse := by
  simp [pairOut, reverse_dbl]

theorem out_U (k : ℕ) (o u : List Bool) (hk : (pairOut o u).length ≤ k) :
    run (Prog.nop 1) (run ElG.coreT (run (progU k)
      (Function.update (inputStore 0 (pairOut o u)) 2 []))) 1 =
      MultiTapeTM.frame o ++ MultiTapeTM.frame u := by
  have hl : (pairOut o u).length = o.length + 2 + 2 * u.length := by
    simp [pairOut, dbl, List.length_flatMap]; ring
  simp only [progU, run_seq, ElG.coreT, run_nop]
  rw [run_revN (o := 3) (x := 0) (by decide) k _ (by simp [inputStore]; omega)]
  rw [run_ddN (u := 5) (a := 6) (b := 7) (e := 8) (d := 9) (x := 3) ⟨by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩ u.reverse o.reverse k _
    (by simp [inputStore, rev_pairOut]) (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]) (by simp; omega)]
  rw [run_revN (o := 10) (x := 3) (by decide) k _ (by simp; omega)]
  rw [run_frmN (o := 1) (a := 10) (by decide) k _ (by simp [inputStore]; omega)]
  rw [run_frmN (o := 1) (a := 5) (by decide) k _ (by simp [inputStore]; omega)]
  simp [Function.update_apply, inputStore]

theorem lf_progU (k : ℕ) : (progU k).LoopFree :=
  ⟨lf_revN _ _ _, lf_ddN _ _ _ _ _ _ _, lf_revN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_progU (k : ℕ) : (progU k).CoinFree := by
  have := cf_revN (3 : Fin 42) 0 k
  have := cf_revN (10 : Fin 42) 3 k
  have := cf_ddN (5 : Fin 42) 6 7 8 9 3 k
  have := fun (o a : Fin 42) => cf_frmN o a k
  simp_all [progU, Prog.CoinFree, Prog.coinFreeB]
theorem shapeU (k : ℕ) : SchnorrM.Shape 0 (progU k) ElG.coreT (Prog.nop 1)
    (3 * 0 + 1 + pcount (progU k)) (pcount (Prog.nop (1 : Fin 42))) :=
  ElG.shapeT (lf_progU k) (cf_progU k) trivial rfl

/-! ### Stage `A` -/

/-- Parse `o` (first component onto `16`) and `u = encH st` (its components onto `3, 5 … 8`). -/
def setupAQ (W : ℕ) : Prog 42 :=
  setupZG W ⨾ rdN 3 28 4 W ⨾ rdN 5 28 4 W ⨾ rdN 6 28 4 W ⨾ rdN 7 28 4 W ⨾ rdN 8 28 4 W

/-- Output `frame (encodeTuple [pwH, Λ, m]) ++ frame m ++ frame L`. -/
def postAQ (pw : List Bool) (W F : ℕ) : Prog 42 :=
  NumberKit.emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 5 W ⨾ .prim (.copy 9 16) ⨾ frmN 30 9 W ⨾
    frmN 1 30 F ⨾ frmN 1 16 W ⨾ frmN 1 8 F

theorem setupZG_preserves (N : ℕ) (j : Fin 42) (h1 : 3 ≤ j.val) (h2 : j.val ≤ 9) :
    (setupZG N).Preserves j := by
  have a : ∀ i : Fin 42, 14 ≤ i.val → j ≠ i := fun i hi h => by rw [h] at h2; omega
  have b : j ≠ 0 := fun h => by rw [h] at h1; simp at h1
  refine ⟨rdN_preserves (a 14 (by decide)) b (a 21 (by decide)) N,
    rdN_preserves (a 28 (by decide)) b (a 27 (by decide)) N,
    EtMM.pairP_preserves (a 15 (by decide)) (a 16 (by decide)) (a 17 (by decide))
      (a 18 (by decide)) (a 20 (by decide)) (a 21 (by decide)) (a 22 (by decide))
      (a 23 (by decide)) N, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Prog.Preserves, Prim.writes, Prog.nop, a 16 (by decide), a 17 (by decide),
      a 29 (by decide)]

theorem out_AQ (pw o F' Λ pk sk L : List Bool) (W F : ℕ) (ho : o.length < W)
    (hu : (encodeTuple [F', Λ, pk, sk, L]).length < W) (hF : 2 * pw.length + 4 * W + 3 ≤ F)
    (hWF : W ≤ F) :
    run (postAQ pw W F) (run ElG.coreT (run (setupAQ W) (Function.update (inputStore 0
      (MultiTapeTM.frame o ++ MultiTapeTM.frame (encodeTuple [F', Λ, pk, sk, L]))) 2 []))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, Λ, (pairOf o).1]) ++
        MultiTapeTM.frame (pairOf o).1 ++ MultiTapeTM.frame L := by
  set u := encodeTuple [F', Λ, pk, sk, L] with hu'
  have hl := hu
  rw [hu', GGM.length_encodeTuple'] at hl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
  obtain ⟨e1, e28, e29, e30, e31, e16, e17⟩ := run_setupZG o u [] W ho hu
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame o ++ MultiTapeTM.frame u)) 2 [] with hs0
  set s1 := run (setupZG W) s0 with hs1
  have eb : ∀ j : Fin 42, 3 ≤ j.val → j.val ≤ 9 → s1 j = [] := by
    intro j h1 h2
    rw [hs1, run_of_preserves _ (lf_setupZG W) (setupZG_preserves W j h1 h2)]
    have : j ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have : j ≠ 2 := fun h => by rw [h] at h1; simp at h1
    simp [hs0, inputStore, *]
  have hpl := HashSignPre.length_pairOf_le o
  rw [setupAQ, run_seq, ← hs1]
  simp only [run_seq]
  rw [run_rdN (o := 3) (x := 28) (d := 4) (by decide) (by decide) (by decide) F'
    (encodeTuple [Λ, pk, sk, L]) W s1 (by rw [e28, hu', encodeTuple_cons])
    (eb 4 (by decide) (by decide)) (by omega)]
  rw [run_rdN (o := 5) (x := 28) (d := 4) (by decide) (by decide) (by decide) Λ
    (encodeTuple [pk, sk, L]) W _ (by simp [encodeTuple_cons]) (by simp [eb 4 (by decide) (by decide)])
    (by omega)]
  rw [run_rdN (o := 6) (x := 28) (d := 4) (by decide) (by decide) (by decide) pk
    (encodeTuple [sk, L]) W _ (by simp [encodeTuple_cons]) (by simp [eb 4 (by decide) (by decide)])
    (by omega)]
  rw [run_rdN (o := 7) (x := 28) (d := 4) (by decide) (by decide) (by decide) sk
    (encodeTuple [L]) W _ (by simp [encodeTuple_cons]) (by simp [eb 4 (by decide) (by decide)])
    (by omega)]
  rw [run_rdN (o := 8) (x := 28) (d := 4) (by decide) (by decide) (by decide) L
    [] W _ (by simp [encodeTuple_cons, encodeTuple_nil])
    (by simp [eb 4 (by decide) (by decide)]) (by omega)]
  have e5 := eb 5 (by decide) (by decide)
  have e8 := eb 8 (by decide) (by decide)
  have e9 := eb 9 (by decide) (by decide)
  rw [ElG.coreT, run_nop]
  simp only [postAQ, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
  rw [run_frmN (o := 30) (a := 5) (by decide) W _ (by simp [Function.update_apply, e5]; omega)]
  rw [run_frmN (o := 30) (a := 9) (by decide) W _ (by simp [Function.update_apply, e16]; omega)]
  rw [run_frmN (o := 1) (a := 30) (by decide) F _ (by
    simp [Function.update_apply, e30, e5, e16, Prog.length_frame]; omega)]
  rw [run_frmN (o := 1) (a := 16) (by decide) W _ (by simp [Function.update_apply, e16]; omega)]
  rw [run_frmN (o := 1) (a := 8) (by decide) F _ (by simp [Function.update_apply, e8]; omega)]
  simp [Function.update_apply, e1, e5, e8, e9, e16, e30, encodeTuple_cons, encodeTuple_nil]

theorem lf_setupAQ (W : ℕ) : (setupAQ W).LoopFree := by
  have := lf_setupZG W
  have := fun (o x d : Fin 42) => lf_rdN o x d W
  simp_all [setupAQ, Prog.LoopFree]
theorem cf_setupAQ (W : ℕ) : (setupAQ W).CoinFree := by
  have := cf_setupZG W
  have := fun (o x d : Fin 42) => cf_rdN' o x d W
  simp_all [setupAQ, Prog.CoinFree, Prog.coinFreeB]
theorem lf_postAQ (pw : List Bool) (W F : ℕ) : (postAQ pw W F).LoopFree := by
  have := fun (o : Fin 42) (C : List Bool) => DHM.lf_emitW o C
  have := fun (o a : Fin 42) => lf_frmN o a W
  have := fun (o a : Fin 42) => lf_frmN o a F
  simp_all [postAQ, Prog.LoopFree]
theorem cf_postAQ (pw : List Bool) (W F : ℕ) : (postAQ pw W F).CoinFree := by
  have := fun (o : Fin 42) (C : List Bool) => cf_emitW' o C
  have := fun (o a : Fin 42) => cf_frmN o a W
  have := fun (o a : Fin 42) => cf_frmN o a F
  simp_all [postAQ, Prog.CoinFree, Prog.coinFreeB]
theorem shapeAQ (pw : List Bool) (W F : ℕ) : SchnorrM.Shape 0 (setupAQ W) ElG.coreT
    (postAQ pw W F) (3 * 0 + 1 + pcount (setupAQ W)) (pcount (postAQ pw W F)) :=
  ElG.shapeT (lf_setupAQ W) (cf_setupAQ W) (lf_postAQ pw W F) (cf_postAQ pw W F)

/-! ### Stage `Z` -/

/-- Decode `h` (onto `22`), read `m` (onto `3`) and the log (onto `5`), scan the log. -/
def setupZQ (W F K : ℕ) : Prog 42 := ElG.setupZ W ⨾ rdN 3 0 4 W ⨾ rdN 5 0 4 F ⨾ scanN W K

/-- Output `encodeTuple [mᵢ, m]` if the scan found an entry. -/
def postZQ (W : ℕ) : Prog 42 := .ifBit 6 (frmN 1 12 W ⨾ frmN 1 3 W) (Prog.nop 1)

/-- The output of the scan. -/
def scanOut (h m : List Bool) (l : List (List Bool × List Bool)) : List Bool :=
  ((l.find? fun e => decide (e.2 = h ∧ e.1 ≠ m)).map fun e => encodeTuple [e.1, m]).getD []

theorem out_ZQ (wH m : List Bool) (l : List (List Bool × List Bool)) (W F K : ℕ)
    (hw : wH.length < W) (hm : m.length < W) (hL : (encL l).length < F) (hK : l.length ≤ K)
    (hent : ∀ e ∈ l, (encodeTuple [e.1, e.2]).length < W) :
    run (postZQ W) (run ElG.coreT (run (setupZQ W F K) (Function.update (inputStore 0
      (MultiTapeTM.frame wH ++ MultiTapeTM.frame m ++ MultiTapeTM.frame (encL l))) 2 []))) 1 =
      scanOut (StreamCipher.dec1 wH) m l := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame wH ++ MultiTapeTM.frame m ++ MultiTapeTM.frame (encL l))) 2 [] with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → s0 j = [] := by
    intro j h0; by_cases h2 : j = 2
    · subst h2; simp [hs0]
    · simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := ElG.run_setupZ W wH (MultiTapeTM.frame m ++ MultiTapeTM.frame (encL l))
    s0 (by simp [hs0, inputStore, List.append_assoc])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1)) hw
  set s1 := run (ElG.setupZ W) s0 with hs1
  have eo : ∀ j : Fin 42, j ≠ 0 → (j.val < 20 ∨ 26 < j.val) → s1 j = [] := by
    intro j a c; rw [zo j a c]; exact hb0 j a
  rw [setupZQ]
  simp only [run_seq]
  rw [← hs1]
  rw [run_rdN (o := 3) (x := 0) (d := 4) (by decide) (by decide) (by decide) m
    (MultiTapeTM.frame (encL l)) W s1 z0 (eo 4 (by decide) (by decide)) hm]
  rw [run_rdN (o := 5) (x := 0) (d := 4) (by decide) (by decide) (by decide) (encL l)
    [] F _ (by simp) (by simp [eo 4 (by decide) (by decide)]) hL]
  set s2 := Function.update (Function.update (Function.update (Function.update s1 3 (s1 3 ++ m)) 0
    (MultiTapeTM.frame (encL l))) 5 (Function.update (Function.update s1 3 (s1 3 ++ m)) 0
      (MultiTapeTM.frame (encL l)) 5 ++ encL l)) 0 [] with hs2
  have f : ∀ j : Fin 42, j ≠ 0 → j ≠ 3 → j ≠ 5 → (j.val < 20 ∨ 26 < j.val) → s2 j = [] := by
    intro j a b c d; simp [hs2, Function.update_apply, a, b, c, eo j a d]
  have g3 : s2 3 = m := by simp [hs2, eo 3 (by decide) (by decide)]
  have g22 : s2 22 = StreamCipher.dec1 wH := by simp [hs2, z22]
  obtain ⟨r6, r12, r1, r3⟩ := run_scanN W K l s2 (by simp [hs2, eo 5 (by decide) (by decide)])
    (f 6 (by decide) (by decide) (by decide) (by decide))
    (f 4 (by decide) (by decide) (by decide) (by decide))
    (f 7 (by decide) (by decide) (by decide) (by decide))
    (f 8 (by decide) (by decide) (by decide) (by decide))
    (f 9 (by decide) (by decide) (by decide) (by decide))
    (f 10 (by decide) (by decide) (by decide) (by decide))
    (f 11 (by decide) (by decide) (by decide) (by decide))
    (f 12 (by decide) (by decide) (by decide) (by decide)) hK hent
  rw [g22, g3] at r6 r12
  have e1 : s2 1 = [] := f 1 (by decide) (by decide) (by decide) (by decide)
  rw [ElG.coreT, run_nop, postZQ, run_ifBit]
  unfold scanOut
  cases hf : l.find? (fun e => decide (e.2 = StreamCipher.dec1 wH ∧ e.1 ≠ m)) with
  | none =>
    rw [hf] at r6 r12
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at r6
    rw [if_neg (by rw [r6]; simp [hd]), run_nop, r1, e1]
    rfl
  | some e =>
    rw [hf] at r6 r12
    simp only [Option.isSome_some, if_true, Option.map_some, Option.getD_some] at r6 r12
    have he := hent e (List.mem_of_find?_eq_some hf)
    rw [ElG.len_tuple2] at he
    rw [if_pos (by rw [r6]; rfl), run_seq]
    rw [run_frmN (o := 1) (a := 12) (by decide) W _ (by rw [r12]; omega)]
    rw [run_frmN (o := 1) (a := 3) (by decide) W _ (by simp [r3, g3]; omega)]
    simp [Function.update_apply, r1, e1, r12, r3, g3, encodeTuple_cons, encodeTuple_nil]

theorem lf_setupZQ (W F K : ℕ) : (setupZQ W F K).LoopFree :=
  ⟨ElG.lf_setupZ W, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_scanN W K⟩
theorem cf_setupZQ (W F K : ℕ) : (setupZQ W F K).CoinFree := by
  have := ElG.cf_setupZ W
  have := cf_rdN' (3 : Fin 42) 0 4 W
  have := cf_rdN' (5 : Fin 42) 0 4 F
  have := cf_scanN W K
  simp_all [setupZQ, Prog.CoinFree, Prog.coinFreeB]
theorem lf_postZQ (W : ℕ) : (postZQ W).LoopFree := ⟨⟨lf_frmN _ _ _, lf_frmN _ _ _⟩, trivial⟩
theorem cf_postZQ (W : ℕ) : (postZQ W).CoinFree := by
  have := fun (o a : Fin 42) => cf_frmN o a W
  simp_all [postZQ, Prog.CoinFree, Prog.coinFreeB, Prog.nop]
theorem shapeZQ (W F K : ℕ) : SchnorrM.Shape 0 (setupZQ W F K) ElG.coreT (postZQ W)
    (3 * 0 + 1 + pcount (setupZQ W F K)) (pcount (postZQ W)) :=
  ElG.shapeT (lf_setupZQ W F K) (cf_setupZQ W F K) (lf_postZQ W) (cf_postZQ W)

end Foundations.HashSignHQ
