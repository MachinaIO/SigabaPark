import Definitions.Def_Foundations_HashSign_SProgs

/-!
# Hash-and-sign (Theorem 13.1): the view programs of the signing and output routines of `B_S`

Continuation of `Def_Foundations_HashSign_SProgs` (Boneh–Shoup v0.6, proof of Theorem 13.1,
p. 533): the programs of channel `0` (a signing query `m` of `A`: hash it, query the host with the
digest if `m ∈ M'`) and channel `3` (the output `(m, σ)` of `A`: answer `(H(Λ, m), σ)`), with the
handler state `st = encodeTuple [Λ, pk]` on view `2`.

* `run_P1s`: on any query `b` (prefix `C = take (L + 1) b`), the view before `H` is
  `vS st (flagW (|C| ∈ Ls)) (encodeTuple [pwH, Λ, C])`;
* `run_P2s`: after `H` (output `W`), the view is `vQ st (frame (dec1 W) ++ 1^lim)` (flag raised, the
  host query on view `36`) if the flag is up, and `lv [] st` otherwise; `run_P3s`: the answer;
* `run_P1o`: the view before `H` is `vO st rF (encodeTuple [pwH, Λ, mF])` with the parsed first
  frame `mF` and rest `rF` of `C` (`mF_eq`, `rF_eq` on `C = frame m ++ R`; `mF_le`, `rF_le` in
  general); `run_P2o`: the answer `frame (dec1 W) ++ rF`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

/-! ### Channel 0: signing queries -/

/-- **Channel 0, before `H`**: the flag `|C| ∈ Ls` on `28`, the input `encodeTuple [pwH, Λ, C]` of
`H` on `40`, the state kept. -/
def P1s (pwH : List Bool) (Ls : List ℕ) (N : ℕ) : Prog 42 :=
  .prim (.copy 16 39) ⨾ msgChk Ls ⨾ emitW 40 (MultiTapeTM.frame pwH) ⨾ .prim (.copy 3 2) ⨾
    rdN 4 3 5 (N + 1) ⨾ frmN 40 4 N ⨾ .prim (.copy 6 39) ⨾ frmN 40 6 N ⨾ keepP [2, 28, 40]

/-- The view before `H` on channel 0. -/
def vS (st f h : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (Function.update (fun _ => []) 2 st) 28 f) 40 h

theorem run_P1s (pwH : List Bool) (Ls : List ℕ) (L N : ℕ) (b Λ pk : List Bool)
    (hΛ : Λ.length ≤ N) (hC : L + 1 ≤ N) :
    run (P1s pwH Ls N) (v0 L b (encodeTuple [Λ, pk])) =
      vS (encodeTuple [Λ, pk]) (EtMM.flagW (decide ((b.take (L + 1)).length ∈ Ls)))
        (encodeTuple [pwH, Λ, b.take (L + 1)]) := by
  set st := encodeTuple [Λ, pk] with hst
  set C := b.take (L + 1) with hCdef
  have hCl : C.length ≤ N := (List.length_take_le _ _).trans hC
  simp only [P1s, run_seq, run_prim]
  set s0 := Prim.apply (Prim.copy 16 39) (v0 L b st) with hs0
  have e0 : ∀ j : Fin 42, j ≠ 16 → s0 j = v0 L b st j := by
    intro j hj; simp [hs0, Prim.apply, hj]
  obtain ⟨m1, m2, m3⟩ := run_msgChk Ls s0 false (by rw [e0 26 (by decide)]; simp [lv])
    (by rw [e0 28 (by decide)]; simp [lv, EtMM.flagW])
  set s1 := run (msgChk Ls) s0 with hs1
  have e140 : s1 40 = [] := by
    rw [m3 40 (by decide) (by decide) (by decide) (by decide), e0 40 (by decide)]; simp [lv]
  have e12 : s1 2 = st := by
    rw [m3 2 (by decide) (by decide) (by decide) (by decide), e0 2 (by decide)]; simp [lv]
  have e639 : s1 39 = C := by
    rw [m3 39 (by decide) (by decide) (by decide) (by decide), e0 39 (by decide)]; simp [lv, hCdef]
  have e15 : s1 5 = [] := by
    rw [m3 5 (by decide) (by decide) (by decide) (by decide), e0 5 (by decide)]; simp [lv]
  have e14 : s1 4 = [] := by
    rw [m3 4 (by decide) (by decide) (by decide) (by decide), e0 4 (by decide)]; simp [lv]
  have e16 : s0 16 = C := by simp [hs0, Prim.apply, lv, hCdef]
  rw [run_emitW]
  set s2 := Function.update s1 40 (s1 40 ++ MultiTapeTM.frame pwH) with hs2
  have h3 : Prim.apply (Prim.copy 3 2) s2 3 = MultiTapeTM.frame Λ ++ (MultiTapeTM.frame pk ++ []) := by
    simp [Prim.apply, hs2, e12, hst, encodeTuple_two]
  rw [run_rdN (o := 4) (x := 3) (d := 5) (by decide) (by decide) (by decide) Λ _ (N + 1) _ h3
    (by simp [Prim.apply, hs2, e15]) (by omega)]
  set s3 := Function.update (Function.update (Prim.apply (Prim.copy 3 2) s2) 4
    (Prim.apply (Prim.copy 3 2) s2 4 ++ Λ)) 3 (MultiTapeTM.frame pk ++ []) with hs3
  have e34 : s3 4 = Λ := by
    simp [hs3, Prim.apply, hs2, e14]
  rw [run_frmN (o := 40) (a := 4) (by decide) N s3 (by rw [e34]; exact hΛ)]
  set s4 := Function.update (Function.update s3 40 (s3 40 ++ MultiTapeTM.frame (s3 4))) 4 [] with hs4
  rw [run_frmN (o := 40) (a := 6) (by decide) N _ (by simp [Prim.apply, hs4, hs3, hs2, e639]; exact hCl)]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [vS, Prim.apply, hs4, hs3, hs2, e12]
    · simp [vS, Prim.apply, hs4, hs3, hs2, m1, e16]
    · simp [vS, Prim.apply, hs4, hs3, hs2, e140, e14, e639, encodeTuple_three]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [vS, Function.update_apply, hi.1, hi.2.1, hi.2.2]

/-- **Channel 0, after `H`**: if the flag is up, the host query `frame (dec1 W) ++ 1^lim` on `36`
and the flag `29`; the state kept. -/
def P2s (N lim : ℕ) : Prog 42 :=
  .ifBit 28 (frmN 0 41 N ⨾ setupZ (N + 1) ⨾ frmN 36 22 N ⨾ emitW 36 (List.replicate lim true) ⨾
    .prim (.snoc 29 true)) (Prog.nop 28) ⨾ keepP [2, 29, 36]

/-- The view with the host query. -/
def vQ (st q : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (Function.update (fun _ => []) 2 st) 29 [true]) 36 q

theorem run_P2s (N lim : ℕ) (st h W : List Bool) (fl : Bool) (hW : W.length ≤ N) :
    run (P2s N lim) (Function.update (vS st (EtMM.flagW fl) h) 41 W) =
      if fl then vQ st (MultiTapeTM.frame (StreamCipher.dec1 W) ++ List.replicate lim true)
      else lv [] st := by
  simp only [P2s, run_seq, run_ifBit]
  set s0 := Function.update (vS st (EtMM.flagW fl) h) 41 W with hs0
  cases fl with
  | false =>
    rw [if_neg (by simp [hs0, vS, EtMM.flagW])]
    rw [run_nop]
    apply keep_eq
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [hs0, vS, lv, EtMM.flagW]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [lv, hi.1]
  | true =>
    rw [if_pos (by simp [hs0, vS, EtMM.flagW]), if_pos rfl]
    simp only [run_seq, run_prim]
    rw [run_frmN (o := 0) (a := 41) (by decide) N s0 (by simpa [hs0] using hW)]
    set s1 := Function.update (Function.update s0 0 (s0 0 ++ MultiTapeTM.frame (s0 41))) 41 []
      with hs1
    have h10 : s1 0 = MultiTapeTM.frame W ++ [] := by simp [hs1, hs0, vS]
    obtain ⟨z22, -, zo⟩ := run_setupZ (N + 1) W [] s1 h10
      (fun j h1 h2 => by
        simp only [hs1, hs0, vS, Function.update_apply]
        have : j ≠ 0 := by rintro rfl; simp at h1
        have : j ≠ 41 := by rintro rfl; simp at h2
        have : j ≠ 40 := by rintro rfl; simp at h2
        have : j ≠ 28 := by rintro rfl; simp at h2
        have : j ≠ 2 := by rintro rfl; simp at h1
        simp [*]) (by omega)
    set s2 := run (setupZ (N + 1)) s1 with hs2
    have e2 : s2 2 = st := by rw [zo 2 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vS]
    have e36 : s2 36 = [] := by rw [zo 36 (by decide) (Or.inr (by decide))]; simp [hs1, hs0, vS]
    have e29 : s2 29 = [] := by rw [zo 29 (by decide) (Or.inr (by decide))]; simp [hs1, hs0, vS]
    rw [run_frmN (o := 36) (a := 22) (by decide) N s2 (by
      rw [z22]; exact (length_dec1_le W).trans hW), run_emitW]
    apply keep_eq
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [Prim.apply, vQ, e2, e36, e29, z22]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [vQ, Function.update_apply, hi.1, hi.2.1, hi.2.2]

/-- **Channel 0, after the host query**: answer the host's answer, keep the state. -/
def P3s : Prog 42 := .prim (.copy 1 37) ⨾ keepP [1, 2]

theorem run_P3s (st q R : List Bool) : run P3s (Function.update (vQ st q) 37 R) = lv R st := by
  simp only [P3s, run_seq, run_prim]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Prim.apply, vQ, lv]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [lv, hi.1, hi.2]

/-! ### Channel 3: the output of `A` -/

/-- The part of channel 3 before the parse: `frame pwH ++ frame Λ` on `40`. -/
def preO (pwH : List Bool) (N : ℕ) : Prog 42 :=
  emitW 40 (MultiTapeTM.frame pwH) ⨾ .prim (.copy 3 2) ⨾ rdN 4 3 5 (N + 1) ⨾ frmN 40 4 N

/-- The parse of channel 3: the first frame of the query onto `8`, the rest on `7`. -/
def parseO (N : ℕ) : Prog 42 := .prim (.copy 7 39) ⨾ rdN 8 7 5 N

/-- **Channel 3, before `H`**: the input `encodeTuple [pwH, Λ, mF]` of `H` on `40`, the rest `rF`
of the query on `7`, the state kept. -/
def P1o (pwH : List Bool) (N : ℕ) : Prog 42 :=
  preO pwH N ⨾ parseO N ⨾ frmN 40 8 N ⨾ keepP [2, 7, 40]

/-- The parsed message. -/
def mF (pwH : List Bool) (L N : ℕ) (b st : List Bool) : List Bool :=
  run (parseO N) (run (preO pwH N) (v0 L b st)) 8

/-- The rest of the query. -/
def rF (pwH : List Bool) (L N : ℕ) (b st : List Bool) : List Bool :=
  run (parseO N) (run (preO pwH N) (v0 L b st)) 7

/-- The view before `H` on channel 3. -/
def vO (st r h : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (Function.update (fun _ => []) 2 st) 7 r) 40 h

/-- The store after `preO`. -/
theorem run_preO (pwH : List Bool) (L N : ℕ) (b Λ pk : List Bool) (hΛ : Λ.length ≤ N) :
    ∀ j : Fin 42, j ∉ [3, 4] →
      run (preO pwH N) (v0 L b (encodeTuple [Λ, pk])) j =
        if j = 40 then MultiTapeTM.frame pwH ++ MultiTapeTM.frame Λ else
          v0 L b (encodeTuple [Λ, pk]) j := by
  intro j hj
  simp only [preO, run_seq, run_prim, run_emitW]
  set s0 := Function.update (v0 L b (encodeTuple [Λ, pk])) 40
    (v0 L b (encodeTuple [Λ, pk]) 40 ++ MultiTapeTM.frame pwH) with hs0
  have h3 : Prim.apply (Prim.copy 3 2) s0 3 = MultiTapeTM.frame Λ ++ (MultiTapeTM.frame pk ++ []) := by
    simp [Prim.apply, hs0, lv, encodeTuple_two]
  rw [run_rdN (o := 4) (x := 3) (d := 5) (by decide) (by decide) (by decide) Λ _ (N + 1) _ h3
    (by simp [Prim.apply, hs0, lv]) (by omega)]
  rw [run_frmN (o := 40) (a := 4) (by decide) N _ (by simp [Prim.apply, hs0, lv]; exact hΛ)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  by_cases h40 : j = 40
  · subst h40; simp [Prim.apply, hs0, lv]
  · simp [Prim.apply, hs0, Function.update_apply, h40, hj.1, hj.2]

theorem run_parseO_other (N : ℕ) (s : Store 42) (j : Fin 42) (h7 : j ≠ 7) (h8 : j ≠ 8)
    (h5 : j ≠ 5) : run (parseO N) s j = s j := by
  simp only [parseO, run_seq, run_prim]
  rw [run_rdN_other (o := (8 : Fin 42)) (x := 7) (d := 5) h8 h7 h5]
  simp [Prim.apply, h7]

theorem mF_le (pwH : List Bool) (L N : ℕ) (b Λ pk : List Bool) (hΛ : Λ.length ≤ N) :
    (mF pwH L N b (encodeTuple [Λ, pk])).length ≤ N := by
  unfold mF parseO
  simp only [run_seq, run_prim]
  refine (len_rdN_o (o := (8 : Fin 42)) (x := 7) (d := 5) (by decide) (by decide) (by decide) N
    _).trans ?_
  have e8 := run_preO pwH L N b Λ pk hΛ 8 (by decide)
  simp [Prim.apply, e8, lv]

theorem rF_le (pwH : List Bool) (L N : ℕ) (b Λ pk : List Bool) (hΛ : Λ.length ≤ N) :
    (rF pwH L N b (encodeTuple [Λ, pk])).length ≤ L + 1 := by
  unfold rF parseO
  simp only [run_seq, run_prim]
  refine (len_rdN_x (o := (8 : Fin 42)) (x := 7) (d := 5) (by decide) (by decide) (by decide) N
    _).trans ?_
  have e39 := run_preO pwH L N b Λ pk hΛ 39 (by decide)
  simp [Prim.apply, e39, lv]

/-- **The parse of a well-formed output** `frame m ++ R`. -/
theorem mF_rF_eq (pwH : List Bool) (L N : ℕ) (b Λ pk m R : List Bool) (hΛ : Λ.length ≤ N)
    (hb : b.take (L + 1) = MultiTapeTM.frame m ++ R) (hm : m.length < N) :
    mF pwH L N b (encodeTuple [Λ, pk]) = m ∧ rF pwH L N b (encodeTuple [Λ, pk]) = R := by
  unfold mF rF parseO
  simp only [run_seq, run_prim]
  have e39 := run_preO pwH L N b Λ pk hΛ 39 (by decide)
  have e8 := run_preO pwH L N b Λ pk hΛ 8 (by decide)
  have e5 := run_preO pwH L N b Λ pk hΛ 5 (by decide)
  have h7 : Prim.apply (Prim.copy 7 39) (run (preO pwH N) (v0 L b (encodeTuple [Λ, pk]))) 7 =
      MultiTapeTM.frame m ++ R := by
    simp [Prim.apply, e39, lv, hb]
  rw [run_rdN (o := 8) (x := 7) (d := 5) (by decide) (by decide) (by decide) m R N _ h7
    (by simp [Prim.apply, e5, lv]) hm]
  constructor
  · simp [Prim.apply, e8, lv]
  · simp

theorem run_P1o (pwH : List Bool) (L N : ℕ) (b Λ pk : List Bool) (hΛ : Λ.length ≤ N) :
    run (P1o pwH N) (v0 L b (encodeTuple [Λ, pk])) =
      vO (encodeTuple [Λ, pk]) (rF pwH L N b (encodeTuple [Λ, pk]))
        (encodeTuple [pwH, Λ, mF pwH L N b (encodeTuple [Λ, pk])]) := by
  simp only [P1o, run_seq]
  set s := run (parseO N) (run (preO pwH N) (v0 L b (encodeTuple [Λ, pk]))) with hs
  have e40 : s 40 = MultiTapeTM.frame pwH ++ MultiTapeTM.frame Λ := by
    rw [hs, run_parseO_other N _ 40 (by decide) (by decide) (by decide),
      run_preO pwH L N b Λ pk hΛ 40 (by decide), if_pos rfl]
  have e2 : s 2 = encodeTuple [Λ, pk] := by
    rw [hs, run_parseO_other N _ 2 (by decide) (by decide) (by decide),
      run_preO pwH L N b Λ pk hΛ 2 (by decide), if_neg (by decide)]
    simp [lv]
  have e8 : s 8 = mF pwH L N b (encodeTuple [Λ, pk]) := rfl
  have e7 : s 7 = rF pwH L N b (encodeTuple [Λ, pk]) := rfl
  rw [run_frmN (o := 40) (a := 8) (by decide) N s (by rw [e8]; exact mF_le pwH L N b Λ pk hΛ)]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [vO, e2]
    · simp [vO, e7]
    · simp [vO, e40, e8, encodeTuple_three]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [vO, Function.update_apply, hi.1, hi.2.1, hi.2.2]

/-- **Channel 3, after `H`**: answer `frame (dec1 W) ++ r`, keep the state. -/
def P2o (N : ℕ) : Prog 42 :=
  frmN 0 41 N ⨾ setupZ (N + 1) ⨾ frmN 1 22 N ⨾ moveN 1 7 N ⨾ keepP [1, 2]

theorem run_P2o (N : ℕ) (st r h W : List Bool) (hW : W.length ≤ N) (hr : r.length ≤ N) :
    run (P2o N) (Function.update (vO st r h) 41 W) =
      lv (MultiTapeTM.frame (StreamCipher.dec1 W) ++ r) st := by
  simp only [P2o, run_seq]
  set s0 := Function.update (vO st r h) 41 W with hs0
  rw [run_frmN (o := 0) (a := 41) (by decide) N s0 (by simpa [hs0] using hW)]
  set s1 := Function.update (Function.update s0 0 (s0 0 ++ MultiTapeTM.frame (s0 41))) 41 []
    with hs1
  have h10 : s1 0 = MultiTapeTM.frame W ++ [] := by simp [hs1, hs0, vO]
  obtain ⟨z22, -, zo⟩ := run_setupZ (N + 1) W [] s1 h10
    (fun j h1 h2 => by
      simp only [hs1, hs0, vO, Function.update_apply]
      have : j ≠ 0 := by rintro rfl; simp at h1
      have : j ≠ 41 := by rintro rfl; simp at h2
      have : j ≠ 40 := by rintro rfl; simp at h2
      have : j ≠ 7 := by rintro rfl; simp at h1
      have : j ≠ 2 := by rintro rfl; simp at h1
      simp [*]) (by omega)
  set s2 := run (setupZ (N + 1)) s1 with hs2
  have e2 : s2 2 = st := by rw [zo 2 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vO]
  have e7 : s2 7 = r := by rw [zo 7 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vO]
  have e1 : s2 1 = [] := by rw [zo 1 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vO]
  rw [run_frmN (o := 1) (a := 22) (by decide) N s2 (by
    rw [z22]; exact (length_dec1_le W).trans hW)]
  rw [run_moveN (show (1 : Fin 42) ≠ 7 by decide)]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp [lv, e1, e7, z22, List.take_of_length_le hr]
    · simp [lv, e2]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [lv, hi.1, hi.2]

end Foundations.HashSignS
