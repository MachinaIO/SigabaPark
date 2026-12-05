import Definitions.Def_Foundations_EtM_Machines
import Definitions.Def_Foundations_Impl_HashSign

/-!
# Hash-and-sign: the glue programs

Boneh–Shoup (v0.6), Section 13.2: the machines of `S'((Λ, sk), m) = S(sk, H(Λ, m))` are built as
`A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z` (`Machine.andThenLin`; `⟨M⟩ = Carry.onFirst M nn`), with the bounded
word programs of `Def_Foundations_ElGamal_Machines` (`rdN`: read a frame; `frmN`: frame a word;
`setupZ`: read a frame and decode it as a one-variable output word). This file proves the laws of
the glue programs:

* `out_A` (stage `A` of `S'`): on `encodeTuple [pw', encodeTuple [Λ, sk], m]`, output
  `frame (encodeTuple [pwH, Λ, m]) ++ frame sk` (the input of `H` and the signing key);
* `K` is encrypt-then-MAC's `setupKE`/`postKE` (`EtMM.out_KE`): on `frame w_H ++ frame sk`,
  output `frame (encodeTuple [pwS, sk, h]) ++ frame h` with `h = dec1 w_H`;
* `out_Z` (stage `Z`): on `frame w ++ R`, output `frame (dec1 w)` (the one-variable output word
  of `dec1 w`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

/-! ### Stage `A` -/

/-- Read `pw'` (onto `20`), `sk' = encodeTuple [Λ, sk]` (onto `28`) and `m` (onto `29`); split
`sk'` into `Λ` (onto `31`) and `sk` (onto `32`). -/
def setupA (N : ℕ) : Prog 42 :=
  rdN 20 0 21 N ⨾ rdN 28 0 27 N ⨾ rdN 29 0 27 N ⨾ rdN 31 28 27 N ⨾ rdN 32 28 27 N

/-- Output `frame (encodeTuple [pw, Λ, m]) ++ frame sk`. -/
def postA (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 31 N ⨾ frmN 30 29 N ⨾ frmN 1 30 nn ⨾ frmN 1 32 N

theorem run_setupA (N : ℕ) (a b c d u : List Bool) (ha : a.length < N)
    (hbc : (encodeTuple [b, c]).length < N) (hb : b.length < N) (hc : c.length < N)
    (hd : d.length < N) :
    run (setupA N) (Function.update (inputStore 0 (encodeTuple [a, encodeTuple [b, c], d])) 2 u)
        1 = [] ∧
    run (setupA N) (Function.update (inputStore 0 (encodeTuple [a, encodeTuple [b, c], d])) 2 u)
        29 = d ∧
    run (setupA N) (Function.update (inputStore 0 (encodeTuple [a, encodeTuple [b, c], d])) 2 u)
        30 = [] ∧
    run (setupA N) (Function.update (inputStore 0 (encodeTuple [a, encodeTuple [b, c], d])) 2 u)
        31 = b ∧
    run (setupA N) (Function.update (inputStore 0 (encodeTuple [a, encodeTuple [b, c], d])) 2 u)
        32 = c := by
  set s0 := Function.update (inputStore (0 : Fin 42) (encodeTuple [a, encodeTuple [b, c], d])) 2 u
    with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  have h00 : s0 0 = MultiTapeTM.frame a ++ (MultiTapeTM.frame (encodeTuple [b, c]) ++
      (MultiTapeTM.frame d ++ [])) := by
    simp [hs0, inputStore, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  simp only [setupA, run_seq]
  rw [run_rdN (o := 20) (x := 0) (d := 21) (by decide) (by decide) (by decide) a _ N s0 h00
    (hb0 21 (by decide) (by decide)) ha]
  set s1 := Function.update (Function.update s0 20 (s0 20 ++ a)) 0
    (MultiTapeTM.frame (encodeTuple [b, c]) ++ (MultiTapeTM.frame d ++ [])) with hs1
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) _
    (MultiTapeTM.frame d ++ []) N s1
    (by simp [hs1]) (by simp [hs1, hb0 27 (by decide) (by decide)]) hbc]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ encodeTuple [b, c])) 0
    (MultiTapeTM.frame d ++ []) with hs2
  rw [run_rdN (o := 29) (x := 0) (d := 27) (by decide) (by decide) (by decide) d [] N s2
    (by simp [hs2]) (by simp [hs2, hs1, hb0 27 (by decide) (by decide)]) hd]
  set s3 := Function.update (Function.update s2 29 (s2 29 ++ d)) 0 [] with hs3
  have e28 : s3 28 = MultiTapeTM.frame b ++ (MultiTapeTM.frame c ++ []) := by
    simp [hs3, hs2, hs1, hb0 28 (by decide) (by decide), Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  rw [run_rdN (o := 31) (x := 28) (d := 27) (by decide) (by decide) (by decide) b _ N s3
    e28 (by simp [hs3, hs2, hs1, hb0 27 (by decide) (by decide)]) hb]
  set s4 := Function.update (Function.update s3 31 (s3 31 ++ b)) 28
    (MultiTapeTM.frame c ++ []) with hs4
  rw [run_rdN (o := 32) (x := 28) (d := 27) (by decide) (by decide) (by decide) c [] N s4
    (by simp [hs4]) (by simp [hs4, hs3, hs2, hs1, hb0 27 (by decide) (by decide)]) hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hs4, hs3, hs2, hs1, hb0 1 (by decide) (by decide), hb0 29 (by decide) (by decide),
      hb0 30 (by decide) (by decide), hb0 31 (by decide) (by decide),
      hb0 32 (by decide) (by decide)]

/-- **Stage `A`**: on `encodeTuple [a, encodeTuple [b, c], d]`, output
`frame (encodeTuple [pw, b, d]) ++ frame c`. -/
theorem out_A (pw a b c d u : List Bool) (N nn : ℕ) (ha : a.length < N)
    (hbc : (encodeTuple [b, c]).length < N) (hb : b.length < N) (hc : c.length < N)
    (hd : d.length < N) (hC : (encodeTuple [pw, b, d]).length ≤ nn) :
    run (postA pw N nn) (run coreT (run (setupA N) (Function.update (inputStore 0
      (encodeTuple [a, encodeTuple [b, c], d])) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, b, d]) ++ MultiTapeTM.frame c := by
  obtain ⟨e1, e29, e30, e31, e32⟩ := run_setupA N a b c d u ha hbc hb hc hd
  set s1 := run (setupA N) (Function.update (inputStore 0
      (encodeTuple [a, encodeTuple [b, c], d])) 2 u) with hs1
  rw [coreT, run_nop]
  simp only [postA, run_seq]
  rw [run_emitW]
  set s2 := Function.update s1 30 (s1 30 ++ MultiTapeTM.frame pw) with hs2
  rw [run_frmN (o := 30) (a := 31) (by decide) N s2 (by simp [hs2, e31]; omega)]
  set s3 := Function.update (Function.update s2 30 (s2 30 ++ MultiTapeTM.frame (s2 31))) 31 []
    with hs3
  rw [run_frmN (o := 30) (a := 29) (by decide) N s3 (by simp [hs3, hs2, e29]; omega)]
  set s4 := Function.update (Function.update s3 30 (s3 30 ++ MultiTapeTM.frame (s3 29))) 29 []
    with hs4
  have e430 : s4 30 = encodeTuple [pw, b, d] := by
    simp [hs4, hs3, hs2, e30, e31, e29, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s4 (by rw [e430]; exact hC)]
  set s5 := Function.update (Function.update s4 1 (s4 1 ++ MultiTapeTM.frame (s4 30))) 30 []
    with hs5
  have e532 : s5 32 = c := by simp [hs5, hs4, hs3, hs2, e32]
  rw [run_frmN (o := 1) (a := 32) (by decide) N s5 (by rw [e532]; exact hc.le)]
  have e51 : s5 1 = MultiTapeTM.frame (encodeTuple [pw, b, d]) := by
    rw [← e430]; simp [hs5, hs4, hs3, hs2, e1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 32 by decide), Function.update_self]
  rw [e51, e532]

/-! ### Stage `Z` -/

/-- Output `frame (dec1 w)`. -/
def postZ (N : ℕ) : Prog 42 := frmN 1 22 N

/-- **Stage `Z`**: on `frame w ++ R`, output `frame (dec1 w)`. -/
theorem out_Z (w R u : List Bool) (N : ℕ) (hw : w.length < N) :
    run (postZ N) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ R)) 2 u))) 1 = MultiTapeTM.frame (StreamCipher.dec1 w) := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame w ++ R)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N w R s0 (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  rw [coreT, run_nop, postZ, run_frmN (o := 1) (a := 22) (by decide) N s1 (by
    rw [z22]; exact (length_dec1_le w).trans hw.le)]
  simp [e1, z22]

/-! ### Shapes -/

theorem lf_setupA (N : ℕ) : (setupA N).LoopFree :=
  ⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩
theorem cf_setupA (N : ℕ) : (setupA N).CoinFree :=
  cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _)
    (cf_seq (cf_rdN _ _ _ _) (cf_rdN _ _ _ _))))
theorem lf_postA (pw : List Bool) (N nn : ℕ) : (postA pw N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postA (pw : List Bool) (N nn : ℕ) : (postA pw N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
    (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _))))
theorem shapeA (pw : List Bool) (N nn : ℕ) : SchnorrM.Shape 0 (setupA N) coreT (postA pw N nn)
    (3 * 0 + 1 + pcount (setupA N)) (pcount (postA pw N nn)) :=
  shapeT (lf_setupA N) (cf_setupA N) (lf_postA pw N nn) (cf_postA pw N nn)

theorem lf_postZ (N : ℕ) : (postZ N).LoopFree := lf_frmN _ _ _
theorem cf_postZ (N : ℕ) : (postZ N).CoinFree := cf_frmN _ _ _
theorem shapeZ (N : ℕ) : SchnorrM.Shape 0 (setupZ N) coreT (postZ N)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postZ N)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postZ N) (cf_postZ N)

end Foundations.HashSignM
