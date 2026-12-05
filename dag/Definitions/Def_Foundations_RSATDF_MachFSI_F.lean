import Definitions.Def_Foundations_RSATDF_MachFSI_Core

/-!
# The RSA machine `F(pk, x) = x^e mod n`

Boneh–Shoup v0.6, Section 10.3: the evaluation algorithm of the RSA trapdoor function, as the
42-tape machine `SchnorrM.machB 0 (setupF …) core (post (2ℓ)) nF` (no coins: deterministic).

* `setC`: the constant `c = 1 mod n` on tape `4` (`ZW`, all zeros, if `n = 1`, else the word of
  `1`); the test `n = 1` is one `eq` primitive against the word of `1` on tape `7`.
* `setupF`: skip the parameters frame (`Fpw` bits), read `n` and `x` (padded with one `0` bit to
  `W = 2ℓ + 1` bits) onto tapes `3` and `6`, write `e` (in `size e` bits) on tape `5`, then
  `setC`.
* The core computes `x^e mod n` (`run_core`) and the output frames its `2ℓ` low bits.

Cost: `time + descLen ≤ costF · (ℓ + λ + size e + 1)^8` (`machF_exists_aux`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.RSATDF.FSI

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations RSA MachCommon

/-! ### The constant `1 mod n` -/

/-- The word of `1`, padded. -/
def ONE2 (L : ℕ) : List Bool := toBits L 1 ++ [false]
/-- The zero word of width `L + 1`. -/
def ZW (L : ℕ) : List Bool := List.replicate (L + 1) false
/-- The word of `1 mod n`. -/
def cw (L n : ℕ) : List Bool := if n = 1 then ZW L else ONE2 L

/-- `7 := 1`, `8 := [n = 1]`, `4 := 1 mod n`. -/
def setC (L : ℕ) : Prog 42 :=
  NumberKit.emitW 7 (ONE2 L) ⨾ .prim (.eq 3 7 8) ⨾
    .ifBit 8 (NumberKit.emitW 4 (ZW L)) (NumberKit.emitW 4 (ONE2 L))

theorem toBits_inj' {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    toBits W a = toBits W b ↔ a = b := by
  constructor
  · intro h
    have := congrArg val h
    rwa [ModArith.toBits_lt_val ha, ModArith.toBits_lt_val hb] at this
  · rintro rfl; rfl

theorem run_setC (L n : ℕ) (hL : 1 < 2 ^ L) (hn : n < 2 ^ L) (s : Store 42)
    (h3 : s 3 = toBits L n ++ [false]) (h4 : s 4 = []) (h7 : s 7 = []) :
    run (setC L) s = Function.update (Function.update (Function.update s 7 (ONE2 L)) 8
      [decide (n = 1)]) 4 (cw L n) := by
  have hd : decide (toBits L n ++ [false] = ONE2 L) = decide (n = 1) := by
    rw [ONE2]; simp only [List.append_cancel_right_eq, toBits_inj' hn hL]
  simp only [setC, run_seq, NumberKit.run_emitW, run_prim, Prim.apply, run_ifBit, h7,
    List.nil_append]
  simp only [Function.update_self]
  have e3 : Function.update s 7 (ONE2 L) 3 = toBits L n ++ [false] := by simp [h3]
  rw [e3, hd]
  by_cases hn1 : n = 1
  · subst hn1; simp [cw, h4, Tape.hd]
  · simp [cw, h4, hn1, Tape.hd]

theorem length_cw (L n : ℕ) : (cw L n).length = L + 1 := by
  unfold cw; split_ifs <;> simp [ZW, ONE2]

theorem val_cw (L n : ℕ) (hL : 1 < 2 ^ L) (hn : 1 ≤ n) : val (cw L n) = 1 % n := by
  unfold cw
  split_ifs with h
  · subst h; rw [ZW, ← List.append_nil (List.replicate (L + 1) false), ← List.nil_append
      (List.replicate (L + 1) false ++ []), List.append_nil, val_append_replicate]; simp
  · rw [ONE2, show [false] = List.replicate 1 false from rfl, val_append_replicate,
      ModArith.toBits_lt_val hL, Nat.mod_eq_of_lt (by omega)]

theorem pcount_setC (L : ℕ) : pcount (setC L) = 3 * L + 8 := by
  simp only [setC, pcount, pcount_emitW, ONE2, ZW, List.length_append, length_toBits,
    List.length_singleton, List.length_replicate]; ring

theorem lf_setC (L : ℕ) : (setC L).LoopFree := ⟨lf_emitW _ _, trivial, lf_emitW _ _, lf_emitW _ _⟩
theorem wf_setC (L : ℕ) : (setC L).WF := ⟨NumberKit.wf_emitW _ _, trivial, NumberKit.wf_emitW _ _, NumberKit.wf_emitW _ _⟩
theorem cf_setC (L : ℕ) : (setC L).CoinFree := by
  have h1 := NumberKit.coinFree_emitW (7 : Fin 42) (ONE2 L)
  have h2 := NumberKit.coinFree_emitW (4 : Fin 42) (ZW L)
  have h3 := NumberKit.coinFree_emitW (4 : Fin 42) (ONE2 L)
  simp only [setC, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨h1, trivial, h2, h3⟩

/-! ### The parameters frame -/

/-- The length of the frame of the parameters word. -/
def Fpw (tp : TDF.Params) : ℕ := (MultiTapeTM.frame (TDF.paramsWord tp)).length

theorem Fpw_eq (tp : TDF.Params) : Fpw tp = 4 * tp.secBits + 3 := by
  simp [Fpw, TDF.paramsWord, Prog.length_frame, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    unary]; ring

/-! ### Words -/

theorem val_pad1 {L v : ℕ} (hv : v < 2 ^ L) : val (toBits L v ++ [false]) = v := by
  rw [show [false] = List.replicate 1 false from rfl, val_append_replicate,
    ModArith.toBits_lt_val hv]

theorem length_pad1 (L v : ℕ) : (toBits L v ++ [false]).length = L + 1 := by simp

/-- The state after a loop-free setup that only writes tapes below `19` is `Blank19`. -/
theorem blank_init (x : List Bool) : Blank19 (Function.update (inputStore (0 : Fin 42) x) 2 []) :=
  (blank_input x).update (by decide) _

/-! ### The setup of `F` -/

/-- Skip the parameters, `3 := n ++ 0`, `6 := x ++ 0`, `5 := e`, then `4 := 1 mod n`. -/
def setupF (L : ℕ) (E : List Bool) (Fp : ℕ) : Prog 42 :=
  NumberKit.dropN 0 Fp ⨾ SchnorrImpl.rd 3 L [false] ⨾ SchnorrImpl.rd 6 L [false] ⨾
    NumberKit.emitW 5 E ⨾ setC L

theorem out_F (L e n x Fp : ℕ) (pw : List Bool) (hFp : Fp = (MultiTapeTM.frame pw).length)
    (hL : 1 < 2 ^ L) (hn1 : 1 ≤ n) (hn : n < 2 ^ L) (hx : x < n) :
    run (post L) (run core (run (setupF L (toBits e.size e) Fp)
      (Function.update (inputStore 0 (encodeTuple [pw, toBits L n, toBits L x])) 2 []))) 1 =
      encodeTuple [toBits L (x ^ e % n)] := by
  set s0 := Function.update (inputStore (0 : Fin 42) (encodeTuple [pw, toBits L n, toBits L x])) 2 []
    with hs0
  have hB0 : Blank19 s0 := blank_init _
  have e0 : s0 0 = MultiTapeTM.frame pw ++ encodeTuple [toBits L n, toBits L x] := by
    simp [hs0, inputStore, SchnorrImpl.frame_append]
  have b3 : s0 3 = [] := by simp [hs0, inputStore]
  have b4 : s0 4 = [] := by simp [hs0, inputStore]
  have b5 : s0 5 = [] := by simp [hs0, inputStore]
  have b6 : s0 6 = [] := by simp [hs0, inputStore]
  have b7 : s0 7 = [] := by simp [hs0, inputStore]
  have b1 : s0 1 = [] := by simp [hs0, inputStore]
  set s1 := run (NumberKit.dropN 0 Fp) s0 with hs1
  have h1 : s1 = Function.update s0 0 (encodeTuple [toBits L n, toBits L x]) :=
    SchnorrImpl.run_skip s0 pw _ e0 Fp hFp
  set s2 := run (SchnorrImpl.rd 3 L [false]) s1 with hs2
  have h2 : s2 = Function.update (Function.update s1 0 (encodeTuple [toBits L x])) 3
      (s1 3 ++ toBits L n ++ [false]) :=
    SchnorrImpl.run_rd (o := 3) (by decide) _ (toBits L n) (encodeTuple [toBits L x]) _
      (by rw [h1]; simp [SchnorrImpl.frame_append]) L (length_toBits _ _)
  set s3 := run (SchnorrImpl.rd 6 L [false]) s2 with hs3
  have h3 : s3 = Function.update (Function.update s2 0 []) 6 (s2 6 ++ toBits L x ++ [false]) :=
    SchnorrImpl.run_rd (o := 6) (by decide) _ (toBits L x) [] _
      (by rw [h2]; simp [SchnorrImpl.frame_append, Prog.encodeTuple_nil]) L (length_toBits _ _)
  set s4 := run (NumberKit.emitW 5 (toBits e.size e)) s3 with hs4
  have h4 : s4 = Function.update s3 5 (s3 5 ++ toBits e.size e) := NumberKit.run_emitW _ _ _
  have hB4 : Blank19 s4 := by
    rw [h4, h3, h2, h1]
    exact ((((hB0.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _ |>.update (by decide) _
  have f3 : s4 3 = toBits L n ++ [false] := by rw [h4, h3, h2, h1]; simp [b3]
  have f4 : s4 4 = [] := by rw [h4, h3, h2, h1]; simp [b4]
  have f5 : s4 5 = toBits e.size e := by rw [h4, h3, h2, h1]; simp [b5]
  have f6 : s4 6 = toBits L x ++ [false] := by rw [h4, h3, h2, h1]; simp [b6]
  have f7 : s4 7 = [] := by rw [h4, h3, h2, h1]; simp [b7]
  have f1 : s4 1 = [] := by rw [h4, h3, h2, h1]; simp [b1]
  have hset : run (setupF L (toBits e.size e) Fp) s0 = run (setC L) s4 := rfl
  rw [hset, run_setC L n hL hn s4 f3 f4 f7]
  set s := Function.update (Function.update (Function.update s4 7 (ONE2 L)) 8 [decide (n = 1)]) 4
    (cw L n) with hs
  have hB : Blank19 s := ((hB4.update (by decide) _).update (by decide) _).update (by decide) _
  have g3 : s 3 = toBits L n ++ [false] := by simp [hs, f3]
  have g4 : s 4 = cw L n := by simp [hs]
  have g5 : s 5 = toBits e.size e := by simp [hs, f5]
  have g6 : s 6 = toBits L x ++ [false] := by simp [hs, f6]
  have g1 : s 1 = [] := by simp [hs, f1]
  obtain ⟨c10, c1⟩ := run_core s hB n (L + 1) hn1 (by rw [pow_succ]; omega)
    (by rw [g3, length_pad1]) (by rw [g3, val_pad1 hn]) (by rw [g4, length_cw])
    (by rw [g4, val_cw L n hL hn1])
  rw [run_post_out L (L + 1) _ (by omega) _ (by rw [c1, g1]) c10, g6, g5, val_pad1 (by omega),
    ModArith.toBits_lt_val (Nat.lt_size_self e)]

/-! ### The machine `F` and its cost -/

/-- The input bound of `F`: the parameters frame and two `2ℓ`-bit frames. -/
def nF (tp : TDF.Params) (L : ℕ) : ℕ := Fpw tp + 4 * L + 2
/-- A bound on the primitives of the setup of `F`. -/
def AF (tp : TDF.Params) (L es : ℕ) : ℕ := Fpw tp + 9 * L + es + 20
/-- A bound on the primitives of the outputs. -/
def BF (L : ℕ) : ℕ := 3 * L + 3

theorem shape_F (tp : TDF.Params) (L e : ℕ) :
    Shape 0 (setupF L (toBits e.size e) (Fpw tp)) core (post L) (AF tp L e.size) (BF L) where
  lf_setup := ⟨lf_dropN _ _, SchnorrImpl.lf_rd _ _ _, SchnorrImpl.lf_rd _ _ _, lf_emitW _ _,
    lf_setC L⟩
  cf_setup := SchnorrImpl.cf_seq (NumberKit.coinFree_dropN _ _) (SchnorrImpl.cf_seq
    (SchnorrImpl.cf_rd _ _ _) (SchnorrImpl.cf_seq (SchnorrImpl.cf_rd _ _ _) (SchnorrImpl.cf_seq
    (NumberKit.coinFree_emitW _ _) (cf_setC L))))
  wf_setup := ⟨NumberKit.wf_dropN _ _, SchnorrImpl.wf_rd _ _ _, SchnorrImpl.wf_rd _ _ _,
    NumberKit.wf_emitW _ _, wf_setC L⟩
  ng_core := ng_core
  wf_core := wf_core
  tbC_core := by rw [tbC_core]; norm_num
  tbD_core := le_of_eq tbD_core
  lf_post := lf_post L
  cf_post := cf_post L
  wf_post := wf_post L
  pc_pre := by
    simp only [setupF, pcount, DHM.pcount_dropN, SchnorrImpl.pcount_rd, pcount_emitW,
      pcount_setC, length_toBits, List.length_singleton, AF]
    omega
  pc_post := by rw [pcount_post, BF]

/-- The machine `F`. -/
noncomputable def machF (tp : TDF.Params) (rp : RSA.Params) : Machine :=
  machB 0 (setupF (2 * rp.primeBits) (toBits rp.e.size rp.e) (Fpw tp)) core
    (post (2 * rp.primeBits)) (nF tp (2 * rp.primeBits))

/-- The constant of the cost bound of `F`. -/
def costF : ℕ := 8018 * 100 ^ 4 + 1038 * 3 ^ 42 * 70000 ^ 2

theorem cost_assembly {T D X : ℕ} (hT : T ≤ 8018 * (100 * X) ^ 4 + D)
    (hD : D = 1038 * 3 ^ 42 * (70000 * X) ^ 2) :
    T ≤ costF * X ^ 4 := by
  subst hD
  have p1 : (100 * X) ^ 4 = 100 ^ 4 * X ^ 4 := by ring
  have p2 : (70000 * X) ^ 2 ≤ 70000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (70000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (70000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at hT
  unfold costF
  nlinarith

theorem machF_exists_aux : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params), 3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n x : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → x < n →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
            natWord (2 * rp.primeBits) x]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (x ^ rp.e % n)]) := by
  refine ⟨costF, 4, fun tp rp hℓ => ⟨machF tp rp, deterministic_machB (shape_F tp _ _) _, ?_, ?_⟩⟩
  · set X := rp.primeBits + tp.secBits + rp.e.size + 1 with hX
    have hF := Fpw_eq tp
    have hY : nF tp (2 * rp.primeBits) + AF tp (2 * rp.primeBits) rp.e.size +
        BF (2 * rp.primeBits) + 2 ≤ 100 * X := by
      simp only [nF, AF, BF]; omega
    have hZ : 60 * AF tp (2 * rp.primeBits) rp.e.size + 60 * BF (2 * rp.primeBits) + 62000 +
        nF tp (2 * rp.primeBits) + 5 ≤ 70000 * X := by
      simp only [nF, AF, BF]; omega
    exact cost_assembly (SchnorrImpl.mach_cost_le (shape_F tp _ _) size_core _ _ _ hY hZ) rfl
  · intro n x hn1 hn hx
    have hL : 1 < 2 ^ (2 * rp.primeBits) := Nat.one_lt_two_pow (by omega)
    simp only [natWord_eq_toBits]
    rw [machF, run_machB (shape_F tp _ _), BitString.uniformList_zero, PMF.pure_map,
      List.take_of_length_le (by
        simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, nF, Fpw]; omega),
      out_F _ rp.e n x (Fpw tp) (TDF.paramsWord tp) rfl hL hn1 hn hx]

end Foundations.RSATDF.FSI
