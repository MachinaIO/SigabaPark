import Definitions.Def_Foundations_HashSign_SRoutine

/-!
# Hash-and-sign (Theorem 13.1): the view programs of the routines of `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The five handler routines of the signature
adversary `B_S` are instances of the generic routine `gR` of `Def_Foundations_HashSign_SRoutine`
(prefix of the query on view `39`, program `P1`, machine on view `40 → 41`, program `P2`, optional
host query from view `36` and program `P3`). The handler state on view `2` is
`st = encodeTuple [Λ, pk]`. This file gives the programs and their pure semantics:

* channel `1` (fetch of `A`'s input): `P1f` answers `frame pw' ++ frame st` (`run_P1f`), which is
  `advInput (Λ, pk)` for `st = encodeTuple [Λ, pk]`;
* channel `2` (unused): `P0` keeps the state, answers `[]`;
* channel `4` (input `x = encodeTuple [pwS, pk]` of `B_S`): `P1i` parses the second frame `pkF` of
  the query and writes `frame pwH` (the input of `P`) on view `40` (`run_P1i`, `pkF_eq`); after
  `P`, `P2i` makes the state `encodeTuple [dec1 W, pkF]` (`run_P2i`);
* channel `0` (signing query `m`): `P1s` raises the flag `|m| ∈ M'` (view `28`) and writes the input
  `encodeTuple [pwH, Λ, m]` of `H` (`run_P1s`); after `H`, `P2s` prepares the host query
  `frame (dec1 W) ++ 1^lim` on view `36` with the flag on view `29` if `m ∈ M'` (`run_P2s`);
  `P3s` answers the host's answer (`run_P3s`);
* channel `3` (output `(m, σ)` of `A`): `P1o` parses the first frame `mF` of the query (the rest
  `rF` kept on view `7`) and writes `encodeTuple [pwH, Λ, mF]` (`run_P1o`, `mF_eq`, `rF_eq`); after
  `H`, `P2o` answers `frame (dec1 W) ++ rF` (`run_P2o`), i.e. `encodeTuple [H(Λ, m), σ]`.

The parses are total: on any query they produce some words (`pkF`, `mF`, `rF`, bounded by
`len_rdN_o`, `len_rdN_x`) and leave the other tapes alone (`pres_rdN`), so the routines' laws are
explicit on every query.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

/-! ### Generic facts -/

theorem keep_eq (ks : List (Fin 42)) (s f : Store 42) (h : ∀ i ∈ ks, s i = f i)
    (hf : ∀ i, i ∉ ks → f i = []) : run (keepP ks) s = f := by
  funext i
  rw [run_keepP]
  split_ifs with hi
  · exact h i hi
  · exact (hf i hi).symm

theorem pres_rdLoop {k : ℕ} {o x d i : Fin k} (ho : i ≠ o) (hx : i ≠ x) (hd : i ≠ d) :
    ∀ n, (rdLoop o x d n).Preserves i
  | 0 => by simp [rdLoop, Prog.nop, Prog.Preserves, Prim.writes, ho]
  | n + 1 => ⟨by simp [rdStep, Prog.nop, Prog.Preserves, Prim.writes, ho, hx, hd],
      pres_rdLoop ho hx hd n⟩

/-- `rdN o x d n` writes only `o`, `x`, `d`. -/
theorem pres_rdN {k : ℕ} {o x d i : Fin k} (ho : i ≠ o) (hx : i ≠ x) (hd : i ≠ d) (n : ℕ) :
    (rdN o x d n).Preserves i :=
  ⟨pres_rdLoop ho hx hd n, by simp [Prog.Preserves, Prim.writes, hd]⟩

theorem run_rdN_other {k : ℕ} {o x d i : Fin k} (ho : i ≠ o) (hx : i ≠ x) (hd : i ≠ d) (n : ℕ)
    (s : Store k) : run (rdN o x d n) s i = s i :=
  run_eq_of_preserves _ (cf_rdN o x d n) (pres_rdN ho hx hd n) s

theorem len_rdLoop {k : ℕ} {o x d : Fin k} (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) :
    ∀ n (s : Store k), (run (rdLoop o x d n) s o).length ≤ (s o).length + n ∧
      (run (rdLoop o x d n) s x).length ≤ (s x).length
  | 0, s => by simp [rdLoop]
  | n + 1, s => by
    rw [rdLoop, run_seq]
    obtain ⟨h1, h2⟩ := len_rdLoop hox hod hxd n (run (rdStep o x d) s)
    have hs : (run (rdStep o x d) s o).length ≤ (s o).length + 1 ∧
        (run (rdStep o x d) s x).length ≤ (s x).length := by
      simp only [rdStep, run_ifBlank, run_ifBit]
      split_ifs <;>
        simp [run_seq, run_prim, Prim.apply, Function.update_apply, hox, hod, hxd, hox.symm,
          hod.symm, hxd.symm] <;> omega
    omega

/-- A read frame has at most `n` bits. -/
theorem len_rdN_o {k : ℕ} {o x d : Fin k} (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (n : ℕ)
    (s : Store k) : (run (rdN o x d n) s o).length ≤ (s o).length + n := by
  rw [rdN, run_seq, run_prim]
  simp only [Prim.apply, Function.update_apply, hod, if_false]
  exact (len_rdLoop hox hod hxd n s).1

/-- Reading a frame shortens the read word. -/
theorem len_rdN_x {k : ℕ} {o x d : Fin k} (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (n : ℕ)
    (s : Store k) : (run (rdN o x d n) s x).length ≤ (s x).length := by
  rw [rdN, run_seq, run_prim]
  simp only [Prim.apply, Function.update_apply, hxd, if_false]
  exact (len_rdLoop hox hod hxd n s).2

theorem v0_apply (L : ℕ) (b st : List Bool) (i : Fin 42) :
    v0 L b st i = if i = 39 then b.take (L + 1) else if i = 1 then [] else if i = 2 then st
      else [] := by
  simp only [v0, lv, Function.update_apply]

theorem encodeTuple_two (a c : List Bool) :
    encodeTuple [a, c] = MultiTapeTM.frame a ++ MultiTapeTM.frame c := by
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_single, Prog.encodeTuple_nil]

theorem encodeTuple_three (a c d : List Bool) :
    encodeTuple [a, c, d] =
      MultiTapeTM.frame a ++ MultiTapeTM.frame c ++ MultiTapeTM.frame d := by
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_single, Prog.encodeTuple_nil]

/-! ### Channel 1: the input of `A` -/

/-- **Channel 1**: answer `frame pw ++ frame st`, keep the state. -/
def P1f (pw : List Bool) (N : ℕ) : Prog 42 :=
  emitW 1 (MultiTapeTM.frame pw) ⨾ .prim (.copy 3 2) ⨾ frmN 1 3 N ⨾ keepP [1, 2]

theorem run_P1f (pw : List Bool) (N L : ℕ) (b st : List Bool) (h : st.length ≤ N) :
    run (P1f pw N) (v0 L b st) = lv (MultiTapeTM.frame pw ++ MultiTapeTM.frame st) st := by
  simp only [P1f, run_seq, run_emitW, run_prim, Prim.apply]
  rw [run_frmN (o := 1) (a := 3) (by decide) N _ (by simpa [v0_apply, lv] using h)]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [v0_apply, lv]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [lv, hi.1, hi.2]

/-- The program that keeps only the answer and the state. -/
def P12 : Prog 42 := keepP [1, 2]

theorem run_P12 (a w W : List Bool) :
    run P12 (Function.update (lv a w) 41 W) = lv a w := by
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [lv]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [lv, hi.1, hi.2]

/-! ### Channel 2: nothing -/

/-- **Channel 2**: keep the state, answer `[]`. -/
def P0 : Prog 42 := keepP [2]

theorem run_P0_v0 (L : ℕ) (b st : List Bool) : run P0 (v0 L b st) = lv [] st := by
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; simp [v0_apply, lv]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    simp [lv, hi]

theorem run_P0_lv (st W : List Bool) : run P0 (Function.update (lv [] st) 41 W) = lv [] st := by
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; simp [lv]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    simp [lv, hi]

/-! ### Channel 4: the input of `B_S` -/

/-- The parse of channel 4: the second frame of the query onto `6`. -/
def parseI (N : ℕ) : Prog 42 := .prim (.copy 3 39) ⨾ rdN 4 3 5 N ⨾ rdN 6 3 5 N

/-- The parsed public key. -/
def pkF (L N : ℕ) (b st : List Bool) : List Bool := run (parseI N) (v0 L b st) 6

/-- **Channel 4, before `P`**: parse, keep the key, write `frame pwH` (the input of `P`). -/
def P1i (pwH : List Bool) (N : ℕ) : Prog 42 := parseI N ⨾ keepP [6] ⨾ emitW 40 (MultiTapeTM.frame pwH)

/-- The view before `P` on channel 4. -/
def vI (pwH pk : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (fun _ => []) 6 pk) 40 (MultiTapeTM.frame pwH)

theorem run_P1i (pwH : List Bool) (L N : ℕ) (b st : List Bool) :
    run (P1i pwH N) (v0 L b st) = vI pwH (pkF L N b st) := by
  simp only [P1i, run_seq, run_emitW]
  rw [keep_eq [6] (run (parseI N) (v0 L b st)) (Function.update (fun _ => []) 6 (pkF L N b st))
    (by intro i hi; simp at hi; subst hi; simp [pkF])
    (by intro i hi; simp at hi; simp [Function.update_apply, hi])]
  funext i
  simp [vI, Function.update_apply]

theorem pkF_le (L N : ℕ) (b st : List Bool) : (pkF L N b st).length ≤ N := by
  unfold pkF parseI
  simp only [run_seq, run_prim]
  have h := len_rdN_o (o := (6 : Fin 42)) (x := 3) (d := 5) (by decide) (by decide) (by decide) N
    (run (rdN 4 3 5 N) (Prim.apply (Prim.copy 3 39) (v0 L b st)))
  rw [run_rdN_other (o := (4 : Fin 42)) (x := 3) (d := 5) (by decide) (by decide) (by decide)] at h
  simpa [Prim.apply, v0_apply, lv] using h

/-- **The parsed key of a well-formed input** `encodeTuple [a, c]`. -/
theorem pkF_eq (L N : ℕ) (a c st : List Bool) (ha : a.length < N) (hc : c.length < N)
    (hL : (encodeTuple [a, c]).length ≤ L + 1) :
    pkF L N (encodeTuple [a, c]) st = c := by
  unfold pkF parseI
  simp only [run_seq, run_prim]
  have h3 : Prim.apply (Prim.copy 3 39) (v0 L (encodeTuple [a, c]) st) 3 =
      MultiTapeTM.frame a ++ (MultiTapeTM.frame c ++ []) := by
    simp [Prim.apply, v0_apply, lv, List.take_of_length_le hL, ← encodeTuple_two]
  rw [run_rdN (o := 4) (x := 3) (d := 5) (by decide) (by decide) (by decide) a _ N _ h3
    (by simp [Prim.apply, v0_apply, lv]) ha]
  rw [run_rdN (o := 6) (x := 3) (d := 5) (by decide) (by decide) (by decide) c [] N _
    (by simp) (by simp [Prim.apply, v0_apply, lv]) hc]
  simp [Prim.apply, v0_apply, lv]

/-- **Channel 4, after `P`**: the state becomes `encodeTuple [dec1 W, pk]`. -/
def P2i (N : ℕ) : Prog 42 :=
  frmN 0 41 N ⨾ setupZ (N + 1) ⨾ frmN 2 22 N ⨾ frmN 2 6 N ⨾ keepP [2]

theorem run_P2i (pwH pk W : List Bool) (N : ℕ) (hW : W.length ≤ N) (hpk : pk.length ≤ N) :
    run (P2i N) (Function.update (vI pwH pk) 41 W) =
      lv [] (encodeTuple [StreamCipher.dec1 W, pk]) := by
  simp only [P2i, run_seq]
  set s0 := Function.update (vI pwH pk) 41 W with hs0
  rw [run_frmN (o := 0) (a := 41) (by decide) N s0 (by simpa [hs0] using hW)]
  set s1 := Function.update (Function.update s0 0 (s0 0 ++ MultiTapeTM.frame (s0 41))) 41 []
    with hs1
  have h10 : s1 0 = MultiTapeTM.frame W ++ [] := by simp [hs1, hs0, vI]
  obtain ⟨z22, -, zo⟩ := run_setupZ (N + 1) W [] s1 h10
    (fun j h1 h2 => by
      simp only [hs1, hs0, vI, Function.update_apply]
      have : j ≠ 0 := by rintro rfl; simp at h1
      have : j ≠ 41 := by rintro rfl; simp at h2
      have : j ≠ 40 := by rintro rfl; simp at h2
      have : j ≠ 6 := by rintro rfl; simp at h1
      simp [*]) (by omega)
  set s2 := run (setupZ (N + 1)) s1 with hs2
  have e2 : s2 2 = [] := by rw [zo 2 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vI]
  have e6 : s2 6 = pk := by rw [zo 6 (by decide) (Or.inl (by decide))]; simp [hs1, hs0, vI]
  rw [run_frmN (o := 2) (a := 22) (by decide) N s2 (by
    rw [z22]; exact (length_dec1_le W).trans hW)]
  rw [run_frmN (o := 2) (a := 6) (by decide) N _ (by simp [e6]; exact hpk)]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simp [lv, e2, e6, z22, encodeTuple_two]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    simp [lv, hi]

end Foundations.HashSignS
