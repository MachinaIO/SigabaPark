import Definitions.Def_Foundations_HashSign_Glue

/-!
# Hash-and-sign: the glue programs of `V'`

Boneh–Shoup (v0.6), Section 13.2, (13.1): `V'((Λ, pk), m, σ) := V(pk, H(Λ, m), σ)`, with
signatures longer than `sigCap s` rejected (`HashSign.verLaw`). The machine of `V'` is
`A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨V⟩ ⨟ Z`; this file proves the laws of its glue programs:

* `out_AV` (stage `A`): on `frame a ++ frame (encodeTuple [b, c]) ++ frame d ++ R` (the loaded
  prefix of `encodeTuple [pw', encodeTuple [Λ, pk], m, σ]`), with the flag
  `F = (R.drop (2·cap + 1) = [])` (`|σ| ≤ cap`), output
  `frame (encodeTuple [pw, b, d]) ++ frame c ++ frame σ' ++ frame F`, `σ' = σ` if `F` and `[]`
  otherwise;
* `out_KV` (stage `K`): on `frame w ++ frame pk ++ frame σ ++ frame F`, output
  `frame (encodeTuple [pw, pk, dec1 w, σ]) ++ frame F`;
* `out_ZV` (stage `Z`): on `frame w ++ frame F`, output `frame (dec1 w)` if the flag is raised
  and `frame []` otherwise.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

/-! ### Stage `A` of `V'` -/

/-- Read `pw'`, `pk' = encodeTuple [Λ, pk]`, `m`; split `pk'`; the flag `34` (`|rest| ≤ 2 cap + 1`)
and, if it is raised, `σ` (onto `35`). -/
def setupAV (N cap : ℕ) : Prog 42 :=
  setupA N ⨾ .prim (.copy 33 0) ⨾ NumberKit.dropN 33 (2 * cap + 1) ⨾
    .ifBlank 33 (.prim (.snoc 34 true)) (Prog.nop 34) ⨾ .ifBit 34 (rdN 35 0 27 N) (Prog.nop 35)

/-- Output `frame (encodeTuple [pw, Λ, m]) ++ frame pk ++ frame σ' ++ frame F`. -/
def postAV (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  postA pw N nn ⨾ frmN 1 35 N ⨾ frmN 1 34 N

theorem run_setupA_gen (N : ℕ) (a b c d R u : List Bool) (ha : a.length < N)
    (hbc : (encodeTuple [b, c]).length < N) (hb : b.length < N) (hc : c.length < N)
    (hd : d.length < N) :
    let s := run (setupA N) (Function.update (inputStore 0 (MultiTapeTM.frame a ++
      MultiTapeTM.frame (encodeTuple [b, c]) ++ MultiTapeTM.frame d ++ R)) 2 u)
    s 0 = R ∧ s 1 = [] ∧ s 27 = [] ∧ s 29 = d ∧ s 30 = [] ∧ s 31 = b ∧ s 32 = c ∧ s 33 = [] ∧
      s 34 = [] ∧ s 35 = [] := by
  intro s
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame a ++
      MultiTapeTM.frame (encodeTuple [b, c]) ++ MultiTapeTM.frame d ++ R)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  have h00 : s0 0 = MultiTapeTM.frame a ++ (MultiTapeTM.frame (encodeTuple [b, c]) ++
      (MultiTapeTM.frame d ++ R)) := by
    simp [hs0, inputStore, List.append_assoc]
  simp only [s, setupA, run_seq]
  rw [← hs0, run_rdN (o := 20) (x := 0) (d := 21) (by decide) (by decide) (by decide) a _ N s0 h00
    (hb0 21 (by decide) (by decide)) ha]
  set s1 := Function.update (Function.update s0 20 (s0 20 ++ a)) 0
    (MultiTapeTM.frame (encodeTuple [b, c]) ++ (MultiTapeTM.frame d ++ R)) with hs1
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) _
    (MultiTapeTM.frame d ++ R) N s1
    (by simp [hs1]) (by simp [hs1, hb0 27 (by decide) (by decide)]) hbc]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ encodeTuple [b, c])) 0
    (MultiTapeTM.frame d ++ R) with hs2
  rw [run_rdN (o := 29) (x := 0) (d := 27) (by decide) (by decide) (by decide) d R N s2
    (by simp [hs2]) (by simp [hs2, hs1, hb0 27 (by decide) (by decide)]) hd]
  set s3 := Function.update (Function.update s2 29 (s2 29 ++ d)) 0 R with hs3
  have e28 : s3 28 = MultiTapeTM.frame b ++ (MultiTapeTM.frame c ++ []) := by
    simp [hs3, hs2, hs1, hb0 28 (by decide) (by decide), Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  rw [run_rdN (o := 31) (x := 28) (d := 27) (by decide) (by decide) (by decide) b _ N s3
    e28 (by simp [hs3, hs2, hs1, hb0 27 (by decide) (by decide)]) hb]
  set s4 := Function.update (Function.update s3 31 (s3 31 ++ b)) 28
    (MultiTapeTM.frame c ++ []) with hs4
  rw [run_rdN (o := 32) (x := 28) (d := 27) (by decide) (by decide) (by decide) c [] N s4
    (by simp [hs4]) (by simp [hs4, hs3, hs2, hs1, hb0 27 (by decide) (by decide)]) hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hs4, hs3, hs2, hs1, hb0 1 (by decide) (by decide), hb0 27 (by decide) (by decide),
      hb0 29 (by decide) (by decide), hb0 30 (by decide) (by decide),
      hb0 31 (by decide) (by decide), hb0 32 (by decide) (by decide),
      hb0 33 (by decide) (by decide), hb0 34 (by decide) (by decide),
      hb0 35 (by decide) (by decide)]

/-- The flag of stage `A`: the rest is at most `2 cap + 1` bits long. -/
def capF (cap : ℕ) (R : List Bool) : Bool := decide (R.drop (2 * cap + 1) = [])

/-- **Stage `A` of `V'`**. -/
theorem out_AV (pw a b c d R σ u : List Bool) (N nn cap : ℕ) (ha : a.length < N)
    (hbc : (encodeTuple [b, c]).length < N) (hb : b.length < N) (hc : c.length < N)
    (hd : d.length < N) (hC : (encodeTuple [pw, b, d]).length ≤ nn)
    (hR : capF cap R = true → R = MultiTapeTM.frame σ ++ []) (hσ : σ.length < N) :
    run (postAV pw N nn) (run coreT (run (setupAV N cap) (Function.update (inputStore 0
      (MultiTapeTM.frame a ++ MultiTapeTM.frame (encodeTuple [b, c]) ++ MultiTapeTM.frame d ++ R))
        2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, b, d]) ++ MultiTapeTM.frame c ++
        MultiTapeTM.frame (if capF cap R then σ else []) ++
          MultiTapeTM.frame (EtMM.flagW (capF cap R)) := by
  obtain ⟨e0, e1, e27, e29, e30, e31, e32, e33, e34, e35⟩ :=
    run_setupA_gen N a b c d R u ha hbc hb hc hd
  set s0 := Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame a ++ MultiTapeTM.frame (encodeTuple [b, c]) ++ MultiTapeTM.frame d ++ R))
        2 u with hs0
  set s1 := run (setupA N) s0 with hs1
  set g := capF cap R with hg
  -- the flag and σ
  have hflag : ∃ t : Store 42, run (setupAV N cap) s0 = t ∧ t 1 = [] ∧ t 29 = d ∧ t 30 = [] ∧
      t 31 = b ∧ t 32 = c ∧ t 34 = EtMM.flagW g ∧ t 35 = (if g then σ else []) := by
    refine ⟨_, rfl, ?_⟩
    simp only [setupAV, run_seq, ← hs1]
    rw [run_prim, NumberKit.run_dropN, run_ifBlank]
    have h33 : Function.update (Prim.apply (.copy 33 0) s1) 33
        ((Prim.apply (.copy 33 0) s1 33).drop (2 * cap + 1)) 33 = R.drop (2 * cap + 1) := by
      simp [Prim.apply, e0]
    rw [h33]
    by_cases hgt : g = true
    · have hdrop : (R.drop (2 * cap + 1)) = [] := by
        simpa [hg, capF] using hgt
      have hR' := hR hgt
      rw [if_pos hdrop, run_prim, run_ifBit,
        if_pos (by simp [Prim.apply, Function.update_apply, e34, hd])]
      rw [run_rdN (o := 35) (x := 0) (d := 27) (by decide) (by decide) (by decide) σ [] N _
        (by simp [Prim.apply, Function.update_apply, e0, hR'])
        (by simp [Prim.apply, Function.update_apply, e27]) hσ]
      simp [Prim.apply, Function.update_apply, e1, e29, e30, e31, e32, e34, e35, hgt, EtMM.flagW]
    · have hgf : g = false := by simpa using hgt
      have hdrop : ¬ (R.drop (2 * cap + 1)) = [] := by
        intro h; apply hgt; simp [hg, capF, h]
      rw [if_neg hdrop, run_nop, run_ifBit,
        if_neg (by simp [Prim.apply, Function.update_apply, e34, hd]), run_nop]
      simp [Prim.apply, Function.update_apply, e1, e29, e30, e31, e32, e34, e35, hgf, EtMM.flagW]
  obtain ⟨t, ht, t1, t29, t30, t31, t32, t34, t35⟩ := hflag
  rw [coreT, run_nop, ht]
  simp only [postAV, run_seq]
  have hA : ∀ v : Store 42, v 1 = [] → v 29 = d → v 30 = [] → v 31 = b → v 32 = c →
      run (postA pw N nn) v 1 = MultiTapeTM.frame (encodeTuple [pw, b, d]) ++
        MultiTapeTM.frame c ∧ (∀ j : Fin 42, j ≠ 1 → j ≠ 29 → j ≠ 30 → j ≠ 31 → j ≠ 32 →
          run (postA pw N nn) v j = v j) := by
    intro v v1 v29 v30 v31 v32
    simp only [postA, run_seq]
    rw [run_emitW]
    set s2 := Function.update v 30 (v 30 ++ MultiTapeTM.frame pw) with hs2
    rw [run_frmN (o := 30) (a := 31) (by decide) N s2 (by simp [hs2, v31]; omega)]
    set s3 := Function.update (Function.update s2 30 (s2 30 ++ MultiTapeTM.frame (s2 31))) 31 []
      with hs3
    rw [run_frmN (o := 30) (a := 29) (by decide) N s3 (by simp [hs3, hs2, v29]; omega)]
    set s4 := Function.update (Function.update s3 30 (s3 30 ++ MultiTapeTM.frame (s3 29))) 29 []
      with hs4
    have e430 : s4 30 = encodeTuple [pw, b, d] := by
      simp [hs4, hs3, hs2, v30, v31, v29, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
    rw [run_frmN (o := 1) (a := 30) (by decide) nn s4 (by rw [e430]; exact hC)]
    set s5 := Function.update (Function.update s4 1 (s4 1 ++ MultiTapeTM.frame (s4 30))) 30 []
      with hs5
    have e532 : s5 32 = c := by simp [hs5, hs4, hs3, hs2, v32]
    rw [run_frmN (o := 1) (a := 32) (by decide) N s5 (by rw [e532]; exact hc.le)]
    have e51 : s5 1 = MultiTapeTM.frame (encodeTuple [pw, b, d]) := by
      rw [← e430]; simp [hs5, hs4, hs3, hs2, v1]
    refine ⟨?_, ?_⟩
    · simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 32 by decide), Function.update_self]
      rw [e51, e532]
    · intro j j1 j29 j30 j31 j32
      simp [Function.update_apply, j1, j29, j30, j31, j32, hs5, hs4, hs3, hs2]
  obtain ⟨hA1, hAo⟩ := hA t t1 t29 t30 t31 t32
  set s6 := run (postA pw N nn) t with hs6
  have e635 : s6 35 = if g then σ else [] := by
    rw [hAo 35 (by decide) (by decide) (by decide) (by decide) (by decide), t35]
  have e634 : s6 34 = EtMM.flagW g := by
    rw [hAo 34 (by decide) (by decide) (by decide) (by decide) (by decide), t34]
  rw [run_frmN (o := 1) (a := 35) (by decide) N s6 (by
    rw [e635]; cases g
    · exact Nat.zero_le _
    · exact hσ.le)]
  rw [run_frmN (o := 1) (a := 34) (by decide) N _ (by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), e634]
    cases g
    · exact Nat.zero_le _
    · show 1 ≤ N
      omega)]
  simp [Function.update_apply, hA1, e635, e634, List.append_assoc]

/-! ### Stage `K` of `V'` -/

/-- Read `w` (decoded onto `22`), `pk` (onto `28`), `σ` (onto `29`) and `F` (onto `31`). -/
def setupKV (N : ℕ) : Prog 42 := setupZ N ⨾ rdN 28 0 27 N ⨾ rdN 29 0 27 N ⨾ rdN 31 0 27 N

/-- Output `frame (encodeTuple [pw, pk, dec1 w, σ]) ++ frame F`. -/
def postKV (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 28 N ⨾ frmN 30 22 N ⨾ frmN 30 29 N ⨾
    frmN 1 30 nn ⨾ frmN 1 31 N

/-- **Stage `K` of `V'`**. -/
theorem out_KV (pw w pk σ F u : List Bool) (N nn : ℕ) (hw : w.length < N) (hpk : pk.length < N)
    (hσ : σ.length < N) (hF : F.length < N)
    (hC : (encodeTuple [pw, pk, StreamCipher.dec1 w, σ]).length ≤ nn) :
    run (postKV pw N nn) (run coreT (run (setupKV N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame pk ++ MultiTapeTM.frame σ ++
        MultiTapeTM.frame F)) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, pk, StreamCipher.dec1 w, σ]) ++ MultiTapeTM.frame F := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame w ++ MultiTapeTM.frame pk ++
      MultiTapeTM.frame σ ++ MultiTapeTM.frame F)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N w
    (MultiTapeTM.frame pk ++ (MultiTapeTM.frame σ ++ (MultiTapeTM.frame F ++ []))) s0
    (by simp [hs0, inputStore, List.append_assoc])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have ez : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → (j.val < 20 ∨ 26 < j.val) → s1 j = [] := by
    intro j h0 h2 hj; rw [zo j h0 hj]; exact hb0 j h0 h2
  simp only [setupKV, run_seq, ← hs1, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) pk _ N s1 z0
    (ez 27 (by decide) (by decide) (by decide)) hpk]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ pk)) 0
    (MultiTapeTM.frame σ ++ (MultiTapeTM.frame F ++ [])) with hs2
  rw [run_rdN (o := 29) (x := 0) (d := 27) (by decide) (by decide) (by decide) σ
    (MultiTapeTM.frame F ++ []) N s2
    (by simp [hs2]) (by simp [hs2, ez 27 (by decide) (by decide) (by decide)]) hσ]
  set s3 := Function.update (Function.update s2 29 (s2 29 ++ σ)) 0
    (MultiTapeTM.frame F ++ []) with hs3
  rw [run_rdN (o := 31) (x := 0) (d := 27) (by decide) (by decide) (by decide) F [] N s3
    (by simp [hs3]) (by simp [hs3, hs2, ez 27 (by decide) (by decide) (by decide)]) hF]
  set s4 := Function.update (Function.update s3 31 (s3 31 ++ F)) 0 [] with hs4
  have e28 : s4 28 = pk := by simp [hs4, hs3, hs2, ez 28 (by decide) (by decide) (by decide)]
  have e29 : s4 29 = σ := by simp [hs4, hs3, hs2, ez 29 (by decide) (by decide) (by decide)]
  have e31 : s4 31 = F := by simp [hs4, hs3, hs2, ez 31 (by decide) (by decide) (by decide)]
  have e22 : s4 22 = StreamCipher.dec1 w := by simp [hs4, hs3, hs2, z22]
  have e30 : s4 30 = [] := by simp [hs4, hs3, hs2, ez 30 (by decide) (by decide) (by decide)]
  have e1 : s4 1 = [] := by simp [hs4, hs3, hs2, ez 1 (by decide) (by decide) (by decide)]
  have hdl := (length_dec1_le w).trans hw.le
  simp only [postKV, run_seq]
  rw [run_emitW]
  set t1 := Function.update s4 30 (s4 30 ++ MultiTapeTM.frame pw) with ht1
  rw [run_frmN (o := 30) (a := 28) (by decide) N t1 (by simp [ht1, e28]; omega)]
  set t2 := Function.update (Function.update t1 30 (t1 30 ++ MultiTapeTM.frame (t1 28))) 28 []
    with ht2
  rw [run_frmN (o := 30) (a := 22) (by decide) N t2 (by simp [ht2, ht1, e22]; omega)]
  set t3 := Function.update (Function.update t2 30 (t2 30 ++ MultiTapeTM.frame (t2 22))) 22 []
    with ht3
  rw [run_frmN (o := 30) (a := 29) (by decide) N t3 (by simp [ht3, ht2, ht1, e29]; omega)]
  set t4 := Function.update (Function.update t3 30 (t3 30 ++ MultiTapeTM.frame (t3 29))) 29 []
    with ht4
  have e430 : t4 30 = encodeTuple [pw, pk, StreamCipher.dec1 w, σ] := by
    simp [ht4, ht3, ht2, ht1, e30, e28, e22, e29, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn t4 (by rw [e430]; exact hC)]
  set t5 := Function.update (Function.update t4 1 (t4 1 ++ MultiTapeTM.frame (t4 30))) 30 []
    with ht5
  have e531 : t5 31 = F := by simp [ht5, ht4, ht3, ht2, ht1, e31]
  rw [run_frmN (o := 1) (a := 31) (by decide) N t5 (by rw [e531]; exact hF.le)]
  have e51 : t5 1 = MultiTapeTM.frame (encodeTuple [pw, pk, StreamCipher.dec1 w, σ]) := by
    rw [← e430]; simp [ht5, ht4, ht3, ht2, ht1, e1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 31 by decide), Function.update_self]
  rw [e51, e531]

/-! ### Stage `Z` of `V'` -/

/-- Read `w` (decoded onto `22`) and the flag (onto `28`). -/
def setupZV (N : ℕ) : Prog 42 := setupZ N ⨾ rdN 28 0 27 N

/-- Output `frame (dec1 w)` if the flag is raised, `frame []` otherwise. -/
def postZV (N : ℕ) : Prog 42 := .ifBit 28 (Prog.nop 22) (.prim (.clear 22)) ⨾ frmN 1 22 N

/-- **Stage `Z` of `V'`**. -/
theorem out_ZV (w u : List Bool) (b : Bool) (N : ℕ) (hw : w.length < N) (hN : 2 ≤ N) :
    run (postZV N) (run coreT (run (setupZV N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame (EtMM.flagW b))) 2 u))) 1 =
      MultiTapeTM.frame (if b then StreamCipher.dec1 w else []) := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame w ++ MultiTapeTM.frame (EtMM.flagW b))) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N w (MultiTapeTM.frame (EtMM.flagW b) ++ []) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have ez : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → (j.val < 20 ∨ 26 < j.val) → s1 j = [] := by
    intro j h0 h2 hj; rw [zo j h0 hj]; exact hb0 j h0 h2
  simp only [setupZV, run_seq, ← hs1, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) _ [] N s1 z0
    (ez 27 (by decide) (by decide) (by decide)) (by cases b <;> simp [EtMM.flagW] <;> omega)]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ EtMM.flagW b)) 0 [] with hs2
  have e1 : s2 1 = [] := by simp [hs2, ez 1 (by decide) (by decide) (by decide)]
  have e28 : s2 28 = EtMM.flagW b := by
    simp [hs2, ez 28 (by decide) (by decide) (by decide)]
  have e22 : s2 22 = StreamCipher.dec1 w := by simp [hs2, z22]
  have hdl := (length_dec1_le w).trans hw.le
  simp only [postZV, run_seq, run_ifBit, e28]
  cases b
  · rw [if_neg (by simp [EtMM.flagW, hd]), run_prim]
    rw [run_frmN (o := 1) (a := 22) (by decide) N _ (by simp [Prim.apply])]
    simp [Prim.apply, e1]
  · rw [if_pos (by simp [EtMM.flagW, hd]), run_nop]
    rw [run_frmN (o := 1) (a := 22) (by decide) N _ (by rw [e22]; exact hdl)]
    simp [e1, e22]

/-! ### Shapes -/

theorem lf_setupAV (N cap : ℕ) : (setupAV N cap).LoopFree :=
  ⟨lf_setupA N, trivial, EtMM.lf_dropN' _ _, ⟨trivial, trivial⟩, ⟨lf_rdN _ _ _ _, trivial⟩⟩
theorem cf_setupAV (N cap : ℕ) : (setupAV N cap).CoinFree :=
  cf_seq (cf_setupA N) (cf_seq (cf_prim _) (cf_seq (EtMM.cf_dropN' _ _)
    (cf_seq (EtMM.cf_ifBlank (cf_prim _) (EtMM.cf_nop _))
      (EtMM.cf_ifBit (cf_rdN _ _ _ _) (EtMM.cf_nop _)))))
theorem lf_postAV (pw : List Bool) (N nn : ℕ) : (postAV pw N nn).LoopFree :=
  ⟨lf_postA pw N nn, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postAV (pw : List Bool) (N nn : ℕ) : (postAV pw N nn).CoinFree :=
  cf_seq (cf_postA pw N nn) (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _))
theorem shapeAV (pw : List Bool) (N nn cap : ℕ) :
    SchnorrM.Shape 0 (setupAV N cap) coreT (postAV pw N nn)
      (3 * 0 + 1 + pcount (setupAV N cap)) (pcount (postAV pw N nn)) :=
  shapeT (lf_setupAV N cap) (cf_setupAV N cap) (lf_postAV pw N nn) (cf_postAV pw N nn)

theorem lf_setupKV (N : ℕ) : (setupKV N).LoopFree :=
  ⟨lf_setupZ N, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩
theorem cf_setupKV (N : ℕ) : (setupKV N).CoinFree :=
  cf_seq (cf_setupZ N) (cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _) (cf_rdN _ _ _ _)))
theorem lf_postKV (pw : List Bool) (N nn : ℕ) : (postKV pw N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postKV (pw : List Bool) (N nn : ℕ) : (postKV pw N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
    (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _)))))
theorem shapeKV (pw : List Bool) (N nn : ℕ) : SchnorrM.Shape 0 (setupKV N) coreT (postKV pw N nn)
    (3 * 0 + 1 + pcount (setupKV N)) (pcount (postKV pw N nn)) :=
  shapeT (lf_setupKV N) (cf_setupKV N) (lf_postKV pw N nn) (cf_postKV pw N nn)

theorem lf_setupZV (N : ℕ) : (setupZV N).LoopFree := ⟨lf_setupZ N, lf_rdN _ _ _ _⟩
theorem cf_setupZV (N : ℕ) : (setupZV N).CoinFree := cf_seq (cf_setupZ N) (cf_rdN _ _ _ _)
theorem lf_postZV (N : ℕ) : (postZV N).LoopFree := ⟨⟨trivial, trivial⟩, lf_frmN _ _ _⟩
theorem cf_postZV (N : ℕ) : (postZV N).CoinFree :=
  cf_seq (EtMM.cf_ifBit (EtMM.cf_nop _) (cf_prim _)) (cf_frmN _ _ _)
theorem shapeZV (N : ℕ) : SchnorrM.Shape 0 (setupZV N) coreT (postZV N)
    (3 * 0 + 1 + pcount (setupZV N)) (pcount (postZV N)) :=
  shapeT (lf_setupZV N) (cf_setupZV N) (lf_postZV N) (cf_postZV N)

end Foundations.HashSignM
