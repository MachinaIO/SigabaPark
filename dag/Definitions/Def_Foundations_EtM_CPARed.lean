import Definitions.Def_Foundations_EtM_RedCore

/-!
# The CPA reduction of Theorem 9.2 (encrypt-then-MAC) as an explicit machine

Boneh–Shoup (v0.6), Theorem 9.2, CPA part (p. 367–368): from a CPA adversary `A` against
`E_EtM`, the CPA adversary `B_cpa` against `E` draws `k_m`, relays each query `(m₀, m₁)` of `A` to
its own challenger and answers `(c, S(k_m, c))`; malformed queries get the empty word
(`EtM.cpaEmu`, `EtM.CPAReductionLaw`).

`B_cpa = fwdMachine Hf (fetch A) [] Q L`: `A` fetches its input on a new channel `1`, whose
handler (`fetchP`) draws `k_m` at this first query and answers `Cipher.paramsWord (params …)`;
channel `0`'s handler (`mainM`) runs in a constant number of steps:

1. `takePhase`: the first `L + 1` bits `C` of the query (`L = 4 · max msgLens + 2`);
2. `stA`: parse `C` as a pair (`EtMM.parseP`), check that the two lengths are equal and the key
   drawn; on success, flag view `29` and write `frame C ++ 1^lim` (`lim` the clock of `E`'s
   encryption machine) for the query phase;
3. branch on the flag: `queryPhase` (the host's answer `c`), `stB` (`encodeTuple [pwM, k_m, c]`),
   `machPhase S` (the MAC's signing machine), `stC` (the answer `encodeTuple [c, dec1 w]`).

This file contains the tape programs and their pure semantics.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

/-! ### Small program tools -/

/-- The zeroing digit operation. -/
def zeroOp : DigitOp := fun _ _ c => (false, c)

theorem carryOp_zeroOp (a b : List Bool) :
    (carryOp zeroOp a b).2 = List.replicate a.length false := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [carryOp, zeroOp, ih, List.replicate_succ]

/-- Clear the listed tapes. -/
def clrs : List (Fin 42) → Prog 42
  | [] => Prog.nop 0
  | i :: is => .prim (.clear i) ⨾ clrs is

theorem run_clrs : ∀ (is : List (Fin 42)) (s : Store 42) (j : Fin 42),
    run (clrs is) s j = if j ∈ is then [] else s j
  | [], s, j => by simp [clrs]
  | i :: is, s, j => by
    rw [clrs, run_seq, run_prim, run_clrs is]
    by_cases h1 : j ∈ is
    · simp [h1]
    · by_cases h2 : j = i
      · subst h2; simp [Prim.apply]
      · simp [Prim.apply, h1, h2]

theorem lf_clrs : ∀ is : List (Fin 42), (clrs is).LoopFree
  | [] => by simp [clrs, Prog.nop, Prog.LoopFree]
  | _ :: is => ⟨trivial, lf_clrs is⟩

theorem cf_clrs : ∀ is : List (Fin 42), (clrs is).CoinFree
  | [] => rfl
  | _ :: is => cf_seq2 (cf_prim' _) (cf_clrs is)

/-- Keep only the listed tapes. -/
def keepP (ks : List (Fin 42)) : Prog 42 := clrs ((List.finRange 42).filter (· ∉ ks))

theorem run_keepP (ks : List (Fin 42)) (s : Store 42) (j : Fin 42) :
    run (keepP ks) s j = if j ∈ ks then s j else [] := by
  rw [keepP, run_clrs]
  by_cases h : j ∈ ks <;> simp [h]

/-! ### The parameters -/

section Params

variable (lens : Finset ℕ)

/-- The longest message. -/
def maxL : ℕ := lens.sup id

/-- The prefix of the query that is read: a valid query has at most `Lq` bits. -/
def Lq : ℕ := 4 * maxL lens + 2

theorem le_maxL {l : ℕ} (h : l ∈ lens) : l ≤ maxL lens := Finset.le_sup (f := id) h

end Params

/-! ### Stage A: parse and check the query -/

section StageA

variable (N T0 lim : ℕ) (Ls : List ℕ)

/-- **Stage A**: from `C` (view `39`) and the state (view `2`), the flag `G` (view `29`) and, if
it is raised, `frame C ++ 1^lim` on view `36`; every other tape but the state blank. -/
def stA : Prog 42 :=
  .prim (.copy 3 39) ⨾ frmN 0 3 N ⨾ parseP N T0 Ls ⨾ .prim (.copy 4 16) ⨾ .prim (.copy 5 17) ⨾
    .prim (.carry zeroOp 4 4) ⨾ .prim (.carry zeroOp 5 5) ⨾ .prim (.eq 4 5 6) ⨾
    .ifBit 13 (.ifBit 6 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) (Prog.nop 29))
      (Prog.nop 29) ⨾
    .ifBit 29 (.prim (.copy 3 39) ⨾ frmN 36 3 N ⨾ NumberKit.emitW 36 (List.replicate lim true))
      (Prog.nop 29) ⨾
    keepP [1, 2, 29, 36]

/-- The flag of stage A. -/
noncomputable def gA (T0 : ℕ) (lens : Finset ℕ) (st C : List Bool) : Bool :=
  (parseW T0 lens C).isSome && decide ((outC (parseW T0 lens C)).length =
    (outT (parseW T0 lens C)).length) && decide (st ≠ [])

/-- The view after stage A. -/
noncomputable def vA (T0 lim : ℕ) (lens : Finset ℕ) (st C : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 29 then EtMM.flagW (gA T0 lens st C)
    else if i = 36 then (if gA T0 lens st C then MultiTapeTM.frame C ++ List.replicate lim true
      else []) else []

theorem run_stA (lens : Finset ℕ) (st C : List Bool) (hC : C.length < N) :
    run (stA N T0 lim (lens.sort (· ≤ ·))) (Function.update (lv [] st) 39 C) =
      vA T0 lim lens st C := by
  set v₀ := Function.update (lv [] st) 39 C with hv₀
  have hv0 : ∀ j : Fin 42, j ≠ 2 → j ≠ 39 → v₀ j = [] := by
    intro j h2 h39
    simp [hv₀, lv, h39, h2, Function.update_of_ne h39]
  -- the frame of `C` on view `0`
  set s1 := run (.prim (.copy 3 39) ⨾ frmN 0 3 N) v₀ with hs1
  have hs1e : s1 = Function.update (Function.update (Function.update v₀ 3 C) 0
      (MultiTapeTM.frame C)) 3 [] := by
    rw [hs1, run_seq, run_prim, run_frmN (by decide) N _ (by simp [Prim.apply, hv₀]; omega)]
    simp [Prim.apply, hv₀, lv]
  have hb : ∀ j : Fin 42, 13 ≤ j.val → j.val ≤ 28 → s1 j = [] := by
    intro j h1 h2
    have h0 : j ≠ 0 := by rintro rfl; simp at h1
    have h3 : j ≠ 3 := by rintro rfl; simp at h1
    rw [hs1e, Function.update_of_ne h3, Function.update_of_ne h0, Function.update_of_ne h3]
    exact hv0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h2)
  obtain ⟨p13, p16, p17, pother⟩ := run_parseP N T0 lens C s1 (by rw [hs1e]; simp) hC hb
  set s2 := run (parseP N T0 (lens.sort (· ≤ ·))) s1 with hs2
  have e2 : s2 2 = st := by
    rw [pother 2 (by decide) (by decide), hs1e]; simp [hv₀, lv]
  have e1 : s2 1 = [] := by
    rw [pother 1 (by decide) (by decide), hs1e]; simp [hv₀, lv]
  have e29 : s2 29 = [] := by
    rw [pother 29 (by decide) (by decide), hs1e]; simp [hv₀, lv]
  have e36 : s2 36 = [] := by
    rw [pother 36 (by decide) (by decide), hs1e]; simp [hv₀, lv]
  have e39 : s2 39 = C := by
    rw [pother 39 (by decide) (by decide), hs1e]; simp [hv₀, Function.update_apply]
  -- the rest
  have hrun : run (stA N T0 lim (lens.sort (· ≤ ·))) v₀ =
      run (.prim (.copy 4 16) ⨾ .prim (.copy 5 17) ⨾
      .prim (.carry zeroOp 4 4) ⨾ .prim (.carry zeroOp 5 5) ⨾ .prim (.eq 4 5 6) ⨾
      .ifBit 13 (.ifBit 6 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) (Prog.nop 29))
        (Prog.nop 29) ⨾
      .ifBit 29 (.prim (.copy 3 39) ⨾ frmN 36 3 N ⨾ NumberKit.emitW 36 (List.replicate lim true))
        (Prog.nop 29) ⨾
      keepP [1, 2, 29, 36]) s2 := by
    simp only [stA, run_seq]; rfl
  rw [hrun]
  set r := parseW T0 lens C with hr
  set s3 := run (.prim (.copy 4 16) ⨾ .prim (.copy 5 17) ⨾
      .prim (.carry zeroOp 4 4) ⨾ .prim (.carry zeroOp 5 5) ⨾ .prim (.eq 4 5 6)) s2 with hs3
  have f : ∀ j : Fin 42, j ≠ 4 → j ≠ 5 → j ≠ 6 → s3 j = s2 j := by
    intro j h4 h5 h6
    simp [hs3, run_seq, run_prim, Prim.apply, Function.update_apply, h4, h5, h6]
  have f6 : s3 6 = [decide ((outC r).length = (outT r).length)] := by
    simp [hs3, run_seq, run_prim, Prim.apply, carryOp_zeroOp, p16, p17, ← hr]
  have e3 : run (.prim (.eq 4 5 6)) (run (.prim (.carry zeroOp 5 5)) (run (.prim (.carry zeroOp 4 4))
      (run (.prim (.copy 5 17)) (run (.prim (.copy 4 16)) s2)))) = s3 := by
    rw [hs3]; simp only [run_seq]
  simp only [run_seq]
  rw [e3]
  have h13 : hd (s3 13) = r.isSome := by
    rw [f 13 (by decide) (by decide) (by decide), p13]; simp [outF]
  have h6 : hd (s3 6) = decide ((outC r).length = (outT r).length) := by rw [f6]; rfl
  have g2 : s3 2 = st := by rw [f 2 (by decide) (by decide) (by decide), e2]
  have g1 : s3 1 = [] := by rw [f 1 (by decide) (by decide) (by decide), e1]
  have g29 : s3 29 = [] := by rw [f 29 (by decide) (by decide) (by decide), e29]
  have g36 : s3 36 = [] := by rw [f 36 (by decide) (by decide) (by decide), e36]
  have g39 : s3 39 = C := by rw [f 39 (by decide) (by decide) (by decide), e39]
  have g3 : s3 3 = [] := by
    rw [f 3 (by decide) (by decide) (by decide), pother 3 (by decide) (by decide), hs1e]; simp
  set g := r.isSome && decide ((outC r).length = (outT r).length) && decide (st ≠ []) with hg
  have hA4 : run (.ifBit 13 (.ifBit 6 (.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true)))
      (Prog.nop 29)) (Prog.nop 29)) s3 = if g then Function.update s3 29 [true] else s3 := by
    simp only [run_ifBit, run_ifBlank, run_nop, run_prim, Prim.apply, h13, h6, g2, g29, hg]
    by_cases c1 : r.isSome = true <;> by_cases c2 : (outC r).length = (outT r).length <;>
      by_cases c3 : st = [] <;> simp [c1, c2, c3]
  rw [hA4]
  have hA5 : ∀ t : Store 42, t 3 = [] → t 39 = C → t 36 = [] →
      run (.prim (.copy 3 39) ⨾ frmN 36 3 N ⨾ NumberKit.emitW 36 (List.replicate lim true)) t =
        Function.update (Function.update t 3 []) 36
          (MultiTapeTM.frame C ++ List.replicate lim true) := by
    intro t h3 h39 h36
    rw [run_seq, run_seq, run_prim, run_frmN (by decide) N _ (by simp [Prim.apply, h39]; omega),
      NumberKit.run_emitW]
    funext j
    simp [Prim.apply, Function.update_apply, h39, h36]
    split_ifs <;> simp_all
  have hfin : run (.ifBit 29 (.prim (.copy 3 39) ⨾ frmN 36 3 N ⨾
      NumberKit.emitW 36 (List.replicate lim true)) (Prog.nop 29))
      (if g then Function.update s3 29 [true] else s3) =
      if g then Function.update (Function.update (Function.update s3 29 [true]) 3 []) 36
          (MultiTapeTM.frame C ++ List.replicate lim true) else s3 := by
    by_cases hg' : g = true
    · simp only [hg', if_true]
      rw [run_ifBit, if_pos (by simp [hd]), hA5 _ (by simp [g3]) (by simp [g39]) (by simp [g36])]
    · have hg0 : g = false := by simpa using hg'
      simp only [hg0]
      rw [run_ifBit, if_neg (by simp [g29, hd]), run_nop]
      rfl
  rw [hfin]
  have hvA : vA T0 lim lens st C = fun i => if i = 2 then st else if i = 29 then EtMM.flagW g
      else if i = 36 then (if g then MultiTapeTM.frame C ++ List.replicate lim true else []) else [] :=
    rfl
  rw [hvA]
  funext i
  rw [run_keepP]
  by_cases hi : i ∈ [1, 2, 29, 36]
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases hg' : g = true
    · rcases hi with rfl | rfl | rfl | rfl <;>
        simp [hg', Function.update_apply, g1, g2, EtMM.flagW]
    · have hg0 : g = false := by simpa using hg'
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [hg0, g1, g2, g29, g36, EtMM.flagW]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

end StageA

/-! ### Stage B: the signing machine's input -/

section StageB

/-- **Stage B**: view `40 := encodeTuple [pw, k, R]` (`k` the key behind the flag bit on view `2`,
`R` the host's answer on view `37`); view `36` cleared. -/
def stB (pw : List Bool) (N : ℕ) : Prog 42 :=
  .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾ frmN 40 3 N ⨾
    .prim (.copy 4 37) ⨾ frmN 40 4 N ⨾ .prim (.clear 36)

theorem run_stB (pw : List Bool) (N : ℕ) (v : Store 42) (k R : List Bool) (h2 : v 2 = true :: k)
    (h3 : v 3 = []) (h4 : v 4 = []) (h40 : v 40 = []) (h37 : v 37 = R) (hk : k.length ≤ N)
    (hR : R.length ≤ N) :
    run (stB pw N) v = Function.update (Function.update v 36 []) 40 (encodeTuple [pw, k, R]) := by
  simp only [stB, run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
  rw [run_frmN (o := 40) (a := 3) (by decide) N _ (by simp [h2, hk])]
  rw [run_frmN (o := 40) (a := 4) (by decide) N _ (by simp [Function.update_apply, h37, hR])]
  funext j
  simp only [Function.update_apply]
  by_cases j1 : j = 40
  · subst j1; simp [encodeTuple_cons, encodeTuple_nil, h2, h40, h37]
  · by_cases j2 : j = 36
    · subst j2; simp
    · by_cases j3 : j = 3
      · subst j3; simp [h3]
      · by_cases j4 : j = 4
        · subst j4; simp [h4]
        · simp [j1, j2, j3, j4]

end StageB

/-! ### Stage C: the answer -/

section StageC

/-- **Stage C**: the answer `encodeTuple [R, dec1 w]` (`R` on view `37`, `w` on view `41`); only
the answer and the state are kept. -/
def stC (N : ℕ) : Prog 42 :=
  dec1P 41 7 8 9 10 11 12 N ⨾ frmN 1 37 N ⨾ frmN 1 7 N ⨾ keepP [1, 2]

theorem dist7C : Dist7 (41 : Fin 42) 7 8 9 10 11 12 := by constructor <;> decide

theorem run_stC (N : ℕ) (v : Store 42) (R w st : List Bool) (h1 : v 1 = []) (h2 : v 2 = st)
    (h7 : v 7 = []) (h10 : v 10 = []) (h12 : v 12 = []) (h37 : v 37 = R) (h41 : v 41 = w)
    (hw : w.length ≤ N) (hR : R.length ≤ N) :
    run (stC N) v = lv (encodeTuple [R, StreamCipher.dec1 w]) st := by
  set s1 := run (dec1P 41 7 8 9 10 11 12 N) v with hs1
  have e7 : s1 7 = StreamCipher.dec1 w := by
    rw [hs1, run_dec1P dist7C N v h7 h10 h12 (by rw [h41]; exact hw), h41]
  have pres : ∀ j : Fin 42, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → s1 j = v j :=
    fun j a b c d e f => run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ _)
      (dec1P_preserves a b c d e f N) v
  have e1 : s1 1 = [] := by rw [pres 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), h1]
  have e2 : s1 2 = st := by rw [pres 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), h2]
  have e37 : s1 37 = R := by rw [pres 37 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h37]
  have hd1 : (StreamCipher.dec1 w).length ≤ N := (length_dec1_le w).trans hw
  simp only [stC, run_seq]
  rw [← hs1, run_frmN (o := 1) (a := 37) (by decide) N _ (by rw [e37]; exact hR)]
  rw [run_frmN (o := 1) (a := 7) (by decide) N _ (by simp [e7, hd1])]
  funext j
  rw [run_keepP]
  by_cases hj1 : j = 1
  · subst hj1; simp [lv, e1, e37, e7, encodeTuple_cons, encodeTuple_nil]
  · by_cases hj2 : j = 2
    · subst hj2; simp [lv, e2]
    · simp [lv, hj1, hj2]

end StageC

/-! ### The flag of stage A is the validity of the query -/

section Valid

variable (p : Cipher.Params)

theorem len_pair (c t : List Bool) : (encodeTuple [c, t]).length = 2 * c.length + 2 * t.length + 2 := by
  rw [ElGamalR.length_encodeTuple]; simp; ring

/-- **The flag of stage A**: on the first `Lq + 1` bits of the query, the parse succeeds with equal
lengths exactly when the query is well formed; it is then the whole query. -/
theorem gA_eq (q st : List Bool) (T0 : ℕ) (hT0 : maxL p.msgLens ≤ T0) :
    gA T0 p.msgLens st (q.take (Lq p.msgLens + 1)) =
      ((CPACipher.lorPair p false q).isSome && decide (st ≠ [])) := by
  set C := q.take (Lq p.msgLens + 1) with hC
  unfold gA
  congr 1
  -- the validity of the query
  have hvalid : ∀ m₀ m₁, decodeArgs 2 q = some [m₀, m₁] → Cipher.IsMsg p m₀ → Cipher.IsMsg p m₁ →
      m₀.length = m₁.length → C = q ∧ parseW T0 p.msgLens C = some (m₀, m₁) := by
    intro m₀ m₁ hq h0 h1 hl
    have hqe := (EtM.decodeArgs_some hq).2
    have hm0 := le_maxL _ h0
    have hlen : q.length ≤ Lq p.msgLens := by
      rw [← hqe, len_pair]; unfold Lq; omega
    have hCq : C = q := List.take_of_length_le (by omega)
    refine ⟨hCq, ?_⟩
    rw [hCq, parseW_some]
    exact ⟨hqe.symm, h0, by have := le_maxL _ h1; omega⟩
  rcases hlp : CPACipher.lorPair p false q with _ | m
  · -- invalid query
    simp only [Option.isSome_none, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hpw : parseW T0 p.msgLens C with _ | ⟨c, t⟩
    · left; rfl
    · right
      intro hct
      simp only [outC, outT, Option.getD_some] at hct
      obtain ⟨hCe, hc, -⟩ := parseW_some.mp hpw
      by_cases hqL : q.length ≤ Lq p.msgLens
      · have hCq : C = q := List.take_of_length_le (by omega)
        rw [hCq] at hCe
        have hd : decodeArgs 2 q = some [c, t] := by rw [hCe]; exact EtM.decodeArgs_pair c t
        have : CPACipher.lorPair p false q = some c := by
          unfold CPACipher.lorPair
          rw [hd]
          have hi : Cipher.IsMsg p c ∧ Cipher.IsMsg p t ∧ c.length = t.length :=
            ⟨hc, by unfold Cipher.IsMsg HasLen; rw [← hct]; exact hc, hct⟩
          simp [hi]
        rw [hlp] at this; cases this
      · have hlC : C.length = Lq p.msgLens + 1 := by
          rw [hC, List.length_take]; omega
        have := congrArg List.length hCe
        rw [len_pair, hlC] at this
        unfold Lq at this; omega
  · -- valid query
    simp only [Option.isSome_some, Bool.true_and]
    unfold CPACipher.lorPair at hlp
    rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hq] at hlp <;>
      simp only [reduceCtorEq] at hlp
    by_cases hm : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
    · obtain ⟨hCq, hpw⟩ := hvalid m₀ m₁ hq hm.1 hm.2.1 hm.2.2
      rw [hpw]
      simp [outC, outT, hm.2.2]
    · simp [hm] at hlp

/-- On a well-formed query, the prefix read is the query. -/
theorem take_eq_of_valid (q : List Bool) (h : (CPACipher.lorPair p false q).isSome) :
    q.take (Lq p.msgLens + 1) = q := by
  unfold CPACipher.lorPair at h
  rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hq] at h <;>
    simp only [Option.isSome_none, Bool.false_eq_true] at h
  by_cases hm : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
  · have hqe := (EtM.decodeArgs_some hq).2
    have hm0 := le_maxL _ hm.1
    have hlen : q.length ≤ Lq p.msgLens := by
      rw [← hqe, len_pair]; unfold Lq; omega
    exact List.take_of_length_le (by omega)
  · simp [hm] at h

end Valid

end Foundations.EtMR
