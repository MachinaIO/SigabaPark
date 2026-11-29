import Definitions.Def_Foundations_EtM_CPAFinal

/-!
# The ciphertext-integrity reduction of Theorem 9.2 (encrypt-then-MAC): the programs

Boneh–Shoup (v0.6), Theorem 9.2, CI part (p. 367–368): from a CI adversary `A` against `E_EtM`,
the MAC adversary `B_mac` draws `k_e` and answers each query `m` of `A` (a message) with
`(c, t)`, `c ←R E(k_e, m)` and `t` the answer of its own signing oracle to `c`; other queries get
the empty word (`EtM.ciEmu`, `EtM.CIReductionLaw`).

`B_mac = fwdMachine Hf (fetch A) [] Q L` as for `B_cpa` (`Def_Foundations_EtM_CPAFinal`), with
the main routine (constant time): the prefix `C` of `maxL + 1` bits of the query; stage `ciA`
(`|C|` a message length (`msgChk`) and the key drawn: flag view `29` and write
`encodeTuple [pwE, k_e, C]` on view `40`); on the flag: `machPhase E` (the cipher's encryption
machine), stage `ciB` (`c := dec1 w`, `frame c ++ 1^lim` for the query), the query phase (the tag
`t`), stage `ciC` (the answer `encodeTuple [c, t]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

/-! ### Stage A -/

section CIA

variable (N lim : ℕ) (pw : List Bool) (Ls : List ℕ)

/-- **Stage A of `B_mac`**: the flag `G` (view `29`: `|C| ∈ msgLens` and the key drawn) and, if
it is raised, `encodeTuple [pw, k, C]` on view `40`. -/
def ciA : Prog 42 :=
  .prim (.copy 16 39) ⨾ msgChk Ls ⨾
    .ifBit 28 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) (Prog.nop 29) ⨾
    .ifBit 29 (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾
      frmN 40 3 N ⨾ .prim (.copy 4 39) ⨾ frmN 40 4 N) (Prog.nop 29) ⨾
    keepP [1, 2, 29, 40]

/-- The flag of stage A. -/
def gC (lens : Finset ℕ) (st C : List Bool) : Bool := decide (C.length ∈ lens) && decide (st ≠ [])

/-- The view after stage A. -/
def vC (pw : List Bool) (lens : Finset ℕ) (st C : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 29 then EtMM.flagW (gC lens st C)
    else if i = 40 then (if gC lens st C then encodeTuple [pw, st.tail, C] else []) else []

theorem run_ciA (lens : Finset ℕ) (st C : List Bool) (hC : C.length ≤ N) (hst : st.length ≤ N + 1) :
    run (ciA N pw (lens.sort (· ≤ ·))) (Function.update (lv [] st) 39 C) = vC pw lens st C := by
  set v₀ := Function.update (lv [] st) 39 C with hv₀
  set s1 := run (.prim (.copy 16 39) ⨾ msgChk (lens.sort (· ≤ ·))) v₀ with hs1
  have hu : run (.prim (.copy 16 39)) v₀ = Function.update v₀ 16 C := by
    simp [run_prim, Prim.apply, hv₀]
  obtain ⟨m28, m26, mother⟩ := run_msgChk (lens.sort (· ≤ ·)) (Function.update v₀ 16 C) false
    (by simp [hv₀, lv, Function.update_apply]) (by simp [hv₀, lv, Function.update_apply, EtMM.flagW])
  have hs1e : s1 = run (msgChk (lens.sort (· ≤ ·))) (Function.update v₀ 16 C) := by
    rw [hs1, run_seq, hu]
  have e28 : hd (s1 28) = decide (C.length ∈ lens) := by
    rw [hs1e, m28]; simp only [EtMM.flagW, Bool.false_or, Function.update_self]
    split_ifs with h <;> simp_all [hd, Finset.mem_sort]
  have eo : ∀ j : Fin 42, j ≠ 25 → j ≠ 26 → j ≠ 27 → j ≠ 28 → j ≠ 16 → s1 j = v₀ j := by
    intro j a b c d f
    rw [hs1e, mother j a b c d, Function.update_of_ne f]
  have e2 : s1 2 = st := by rw [eo 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have e1 : s1 1 = [] := by rw [eo 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have e29 : s1 29 = [] := by rw [eo 29 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have e40 : s1 40 = [] := by rw [eo 40 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have e39 : s1 39 = C := by rw [eo 39 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀]
  have e3 : s1 3 = [] := by rw [eo 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have e4 : s1 4 = [] := by rw [eo 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have hrun : run (ciA N pw (lens.sort (· ≤ ·))) v₀ =
      run (.ifBit 28 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) (Prog.nop 29) ⨾
      .ifBit 29 (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾
        frmN 40 3 N ⨾ .prim (.copy 4 39) ⨾ frmN 40 4 N) (Prog.nop 29) ⨾
      keepP [1, 2, 29, 40]) s1 := by
    simp only [ciA, run_seq, hs1]
  rw [hrun]
  set g := gC lens st C with hg
  have hA4 : run (.ifBit 28 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) (Prog.nop 29)) s1 =
      if g then Function.update s1 29 [true] else s1 := by
    simp only [run_ifBit, run_ifBlank, run_nop, run_prim, Prim.apply, e28, e2, e29, hg, gC]
    by_cases c1 : C.length ∈ lens <;> by_cases c3 : st = [] <;> simp [c1, c3]
  have hA5 : ∀ t : Store 42, t 2 = st → t 3 = [] → t 4 = [] → t 39 = C → t 40 = [] →
      st ≠ [] → run (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾
        frmN 40 3 N ⨾ .prim (.copy 4 39) ⨾ frmN 40 4 N) t =
        Function.update t 40 (encodeTuple [pw, st.tail, C]) := by
    intro t h2 h3 h4 h39 h40 hne
    simp only [run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
    rw [run_frmN (o := 40) (a := 3) (by decide) N _ (by simp [h2]; omega)]
    rw [run_frmN (o := 40) (a := 4) (by decide) N _ (by simp [Function.update_apply, h39, hC])]
    funext j
    simp only [Function.update_apply]
    by_cases j1 : j = 40
    · subst j1; simp [encodeTuple_cons, encodeTuple_nil, h2, h40, h39]
    · by_cases j3 : j = 3
      · subst j3; simp [h3]
      · by_cases j4 : j = 4
        · subst j4; simp [h4]
        · simp [j1, j3, j4]
  rw [Prog.run_seq, Prog.run_seq, hA4]
  have hfin : run (.ifBit 29 (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾
      NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾ frmN 40 3 N ⨾ .prim (.copy 4 39) ⨾ frmN 40 4 N)
      (Prog.nop 29)) (if g then Function.update s1 29 [true] else s1) =
      if g then Function.update (Function.update s1 29 [true]) 40 (encodeTuple [pw, st.tail, C])
      else s1 := by
    by_cases hg' : g = true
    · have hne : st ≠ [] := by
        simp only [hg, gC, Bool.and_eq_true, decide_eq_true_eq] at hg'; exact hg'.2
      simp only [hg', if_true]
      rw [run_ifBit, if_pos (by simp [hd]), hA5 _ (by simp [e2]) (by simp [e3]) (by simp [e4])
        (by simp [e39]) (by simp [e40]) hne]
    · have hg0 : g = false := by simpa using hg'
      simp only [hg0]
      rw [run_ifBit, if_neg (by simp [e29, hd]), run_nop]
      rfl
  rw [hfin]
  have hvC : vC pw lens st C = fun i => if i = 2 then st else if i = 29 then EtMM.flagW g
      else if i = 40 then (if g then encodeTuple [pw, st.tail, C] else []) else [] := rfl
  rw [hvC]
  funext i
  rw [run_keepP]
  by_cases hi : i ∈ [1, 2, 29, 40]
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases hg' : g = true
    · rcases hi with rfl | rfl | rfl | rfl <;>
        simp [hg', Function.update_apply, e1, e2, EtMM.flagW]
    · have hg0 : g = false := by simpa using hg'
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [hg0, e1, e2, e29, e40, EtMM.flagW]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

end CIA

/-! ### Stages B and C -/

section CIBC

/-- **Stage B of `B_mac`**: `c := dec1 w` on view `8` (`w` on view `41`) and `frame c ++ 1^lim`
on view `36`; the machine's input and output cleared. -/
def ciB (N lim : ℕ) : Prog 42 :=
  dec1P 41 8 9 10 11 12 13 N ⨾ .prim (.copy 3 8) ⨾ frmN 36 3 N ⨾
    NumberKit.emitW 36 (List.replicate lim true) ⨾ keepP [1, 2, 8, 29, 36]

/-- The view after stage B. -/
def vB (lim : ℕ) (st c : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 8 then c else if i = 29 then [true]
    else if i = 36 then MultiTapeTM.frame c ++ List.replicate lim true else []

theorem dist7B : Dist7 (41 : Fin 42) 8 9 10 11 12 13 := by constructor <;> decide

theorem run_ciB (N lim : ℕ) (v : Store 42) (st w : List Bool) (h1 : v 1 = []) (h2 : v 2 = st)
    (h29 : v 29 = [true]) (h8 : v 8 = []) (h11 : v 11 = []) (h13 : v 13 = []) (h36 : v 36 = [])
    (h3 : v 3 = []) (h41 : v 41 = w) (hw : w.length ≤ N) :
    run (ciB N lim) v = vB lim st (StreamCipher.dec1 w) := by
  set s1 := run (dec1P 41 8 9 10 11 12 13 N) v with hs1
  have e8 : s1 8 = StreamCipher.dec1 w := by
    rw [hs1, run_dec1P dist7B N v h8 h11 h13 (by rw [h41]; exact hw), h41]
  have pres : ∀ j : Fin 42, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → s1 j = v j :=
    fun j a b c d e f => run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ _)
      (dec1P_preserves a b c d e f N) v
  have e2 : s1 2 = st := by rw [pres 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), h2]
  have e29 : s1 29 = [true] := by rw [pres 29 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h29]
  have e36 : s1 36 = [] := by rw [pres 36 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h36]
  have e1 : s1 1 = [] := by rw [pres 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h1]
  have hd1 : (StreamCipher.dec1 w).length ≤ N := (length_dec1_le w).trans hw
  simp only [ciB, run_seq]
  rw [← hs1]
  simp only [run_prim, Prim.apply]
  rw [run_frmN (o := 36) (a := 3) (by decide) N _ (by simp [e8, hd1]), NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  simp only [vB]
  by_cases hi : i ∈ [1, 2, 8, 29, 36]
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Function.update_apply, e1, e2, e8, e29, e36]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]

/-- **Stage C of `B_mac`**: the answer `encodeTuple [c, R]` (`c` on view `8`, `R` on view `37`). -/
def ciC (N : ℕ) : Prog 42 := frmN 1 8 N ⨾ frmN 1 37 N ⨾ keepP [1, 2]

theorem run_ciC (N : ℕ) (v : Store 42) (st c R : List Bool) (h1 : v 1 = []) (h2 : v 2 = st)
    (h8 : v 8 = c) (h37 : v 37 = R) (hc : c.length ≤ N) (hR : R.length ≤ N) :
    run (ciC N) v = lv (encodeTuple [c, R]) st := by
  simp only [ciC, run_seq]
  rw [run_frmN (o := 1) (a := 8) (by decide) N _ (by rw [h8]; exact hc)]
  rw [run_frmN (o := 1) (a := 37) (by decide) N _ (by simp [Function.update_apply, h37, hR])]
  funext j
  rw [run_keepP]
  by_cases hj1 : j = 1
  · subst hj1; simp [lv, h1, h8, h37, encodeTuple_cons, encodeTuple_nil]
  · by_cases hj2 : j = 2
    · subst hj2; simp [lv, h2]
    · simp [lv, hj1, hj2]

end CIBC

/-! ### Program facts -/

section CIFacts

theorem lf_ciA (N : ℕ) (pw : List Bool) (Ls : List ℕ) : (ciA N pw Ls).LoopFree :=
  ⟨trivial, lf_msgChk _, ⟨⟨lf_nop' _, trivial⟩, lf_nop' _⟩,
    ⟨⟨trivial, trivial, DHM.lf_emitW _ _, lf_frmN _ _ _, trivial, lf_frmN _ _ _⟩, lf_nop' _⟩,
    lf_keepP _⟩

theorem cf_ciA (N : ℕ) (pw : List Bool) (Ls : List ℕ) : (ciA N pw Ls).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_msgChk _) (cf_seq2
    (cf_ifBit' (cf_ifBlank' (cf_nop' _) (cf_prim' _)) (cf_nop' _)) (cf_seq2
    (cf_ifBit' (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_emitW42 _ _) (cf_seq2
      (cf_frmN _ _ _) (cf_seq2 (cf_prim' _) (cf_frmN _ _ _)))))) (cf_nop' _)) (cf_keepP _))))

theorem lf_ciB (N lim : ℕ) : (ciB N lim).LoopFree :=
  ⟨lf_dec1P _ _ _ _ _ _ _ _, trivial, lf_frmN _ _ _, DHM.lf_emitW _ _, lf_keepP _⟩

theorem cf_ciB (N lim : ℕ) : (ciB N lim).CoinFree :=
  cf_seq2 (cf_dec1P _ _ _ _ _ _ _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2
    (cf_emitW42 _ _) (cf_keepP _))))

theorem lf_ciC (N : ℕ) : (ciC N).LoopFree := ⟨lf_frmN _ _ _, lf_frmN _ _ _, lf_keepP _⟩

theorem cf_ciC (N : ℕ) : (ciC N).CoinFree :=
  cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_frmN _ _ _) (cf_keepP _))

end CIFacts

end Foundations.EtMR
