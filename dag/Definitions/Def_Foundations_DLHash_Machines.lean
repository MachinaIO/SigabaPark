import Definitions.Def_Foundations_DLHash_Post

/-!
# Explicit machines for the discrete-log hash `H_dl(α, β) = g^α u^β`

Boneh–Shoup (v0.6), Section 10.6.1 (pp. 414–415): the system parameter generator `P` and the hash
function `H` of `H_dl` over the order-`q` subgroup `⟨g⟩` of `Z_p^*`, as tape programs with the
output laws `DLHash.Laws P λ impl (expSampler q t)` of `Def_Foundations_Impl_DLHash`
(`DLHashMach.laws`) and a polynomial cost (`DLHashMach.cost_le`). Together they prove
`Foundations.DLHash.machines_exist` (`DLHashMach.machines_exist`).

Both machines have the 42-tape shape `SchnorrM.machB t setup core post n` of Schnorr's machines
(`Def_Foundations_Schnorr_Machines`: bounded loader for inputs of at most `n` bits, `t` coins, a
loop-free setup, an arithmetic core of placed `ModArith`/`ltP` programs, a loop-free output).
Tapes: `0` input, `1` output, `2` coins, `3 … 9` the constants `q, 1, p, g, q − 1, q − 2, p − 2`
(`setupC`), `10 … 18` registers, `19 … 41` scratch.

* `P`: Schnorr's `coreP1` (`10 := R mod q`, `11 := g^{[10]} mod p`), then output the low `w` bits
  of register `11`: `Λ = P.elt γ` with `γ = R mod q`, i.e. `γ ← expSampler q t`
  (`DHImpl.map_coins`).
* `H`: on `encodeTuple [paramsWord, Λ, m]`: `10 := Λ ‖ 0`, read `m`, split it into
  `12 := lo-half ‖ 0…` and `11 := hi-half ‖ 0…` (`W = w + 1` bits); core:
  `13 := [[12] < q]`, `14 := [[11] < q]` (`ltP`), `15 := g^{[12]} mod p`,
  `16 := [15] · [10]^{[11]} mod p` (`powModP`); output, branching on the flags (`Prog.ifBit`):
  if both are set, `1 ‖ (low w bits of 16) ‖ 0…`, else `0 ‖ lo ‖ hi ‖ 0…`, each framed bit by bit
  — exactly `DLHash.digest γ m` (`out_H`).

## Cost

Input bound `nH = |frame(paramsWord)| + 2w + 4S + 2`, primitive bounds `Ah` (coins and setups) and
`Bh` (outputs). With `X = w + t + λ + 1`: `nH + Ah + Bh + 2 ≤ 200 X` and the state bound
`≤ 70000 X`, so `CRHash.cost ≤ costC · X^4` with
`costC = 2 · 8018 · 200^4 + 2 · 1038 · 3^42 · 70000^2` (`SchnorrImpl.mach_cost_le`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.DLHashMach

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl NumberKit
open Foundations.DLHashM
open scoped ENNReal

variable (P : DLog.ZpParams) (secBits t : ℕ)

/-- The parameters word of `H_dl`. -/
def pwH : List Bool := CRHash.paramsWord (DLHash.params P secBits)

/-- The length of the frame of the parameters word. -/
def FpwH : ℕ := (MultiTapeTM.frame (pwH P secBits)).length

/-- The input bound: `|encodeTuple [paramsWord, Λ, m]|` is at most `nH + 1`. -/
def nH : ℕ := FpwH P secBits + 2 * P.width + 4 * Sw P + 2

/-- The output of `P`: the low `w` bits of register `11`. -/
def postSet : Prog 42 := outG 1 11 P.width

/-- The setup of `H`: constants; skip the parameters; `10 := Λ ‖ 0`; `11 := m`, then split:
`12 := lo-half ‖ 0…`, `11 := hi-half ‖ 0…`. -/
def setupH : Prog 42 :=
  setupC P ⨾ dropN 0 (FpwH P secBits) ⨾ rd 10 P.width [false] ⨾ rd 11 (2 * Sw P) [] ⨾
    moveN 12 11 (Sw P) ⨾ emitW 11 (pad P (Sw P)) ⨾ emitW 12 (pad P (Sw P))

/-- `13 := [[12] < q]`. -/
def uL1 : Fin 11 → Fin 42 := ![13, 19, 12, 3, 20, 21, 22, 23, 24, 25, 26]
/-- `14 := [[11] < q]`. -/
def uL2 : Fin 11 → Fin 42 := ![14, 19, 11, 3, 20, 21, 22, 23, 24, 25, 26]
/-- `15 := (1 · g^{[12]}) mod p`. -/
def uG : Fin 28 → Fin 42 :=
  ![15, 6, 12, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `16 := ([15] · [10]^{[11]}) mod p`. -/
def uU : Fin 28 → Fin 42 :=
  ![16, 10, 11, 5, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]

theorem uL1_inj : Function.Injective uL1 := by decide
theorem uL2_inj : Function.Injective uL2 := by decide
theorem uG_inj : Function.Injective uG := by decide
theorem uU_inj : Function.Injective uU := by decide
theorem uL1_sc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (uL1 i).val := by decide
theorem uL2_sc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (uL2 i).val := by decide
theorem uG_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uG i).val := by decide
theorem uU_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uU i).val := by decide

/-- The arithmetic core of `H`. -/
def coreH : Prog 42 :=
  map uL1 ltP ⨾ map uL2 ltP ⨾ map uG ModArith.powModP ⨾ map uU ModArith.powModP

/-- The zero padding of a digest payload of `m` bits to `max(w, 2S)` bits. -/
def zpad (m : ℕ) : List Bool := List.replicate (DLHash.padLen P - m) false

/-- Output `1 ‖ (low w bits of 16) ‖ 0…`, framed. -/
def outC : Prog 42 :=
  emitW 1 [true, true] ⨾ frameMoveN 1 16 P.width ⨾ emitW 1 (frameBody (zpad P P.width) ++ [false])

/-- Output `0 ‖ lo ‖ hi ‖ 0…`, framed. -/
def outN : Prog 42 :=
  emitW 1 [true, false] ⨾ frameMoveN 1 12 (Sw P) ⨾ frameMoveN 1 11 (Sw P) ⨾
    emitW 1 (frameBody (zpad P (2 * Sw P)) ++ [false])

/-- The output of `H`: the canonical digest if both flags `13`, `14` are set, else the other one. -/
def postH : Prog 42 := .ifBit 13 (.ifBit 14 (outC P) (outN P)) (outN P)

variable {P secBits}

/-! ### The output pieces -/

theorem run_outC (s : Store 42) (h : P.width ≤ (s 16).length) :
    run (outC P) s 1 = s 1 ++ ([true, true] ++ frameBody ((s 16).take P.width) ++
      (frameBody (zpad P P.width) ++ [false])) := by
  simp only [outC, run_seq]
  rw [run_emitW 1 [true, true] s, run_frameMoveN (by decide) _ _ (by simpa using h), run_emitW]
  simp [List.append_assoc]

theorem run_outN (s : Store 42) (h12 : Sw P ≤ (s 12).length) (h11 : Sw P ≤ (s 11).length) :
    run (outN P) s 1 = s 1 ++ ([true, false] ++ frameBody ((s 12).take (Sw P)) ++
      frameBody ((s 11).take (Sw P)) ++ (frameBody (zpad P (2 * Sw P)) ++ [false])) := by
  simp only [outN, run_seq]
  rw [run_emitW 1 [true, false] s,
    run_frameMoveN (x := (12 : Fin 42)) (by decide) _ _ (by simpa using h12)]
  rw [run_frameMoveN (x := (11 : Fin 42)) (by decide) _ _ (by simpa using h11), run_emitW]
  simp [List.append_assoc]

/-! ### The core -/

theorem run_coreH (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hu : (s 10).length = DHImpl.W P) (huv : val (s 10) < P.p)
    (hb : (s 11).length = DHImpl.W P) (ha : (s 12).length = DHImpl.W P) :
    run coreH s 1 = s 1 ∧ run coreH s 11 = s 11 ∧ run coreH s 12 = s 12 ∧
      run coreH s 13 = [decide (val (s 12) < P.q)] ∧ run coreH s 14 = [decide (val (s 11) < P.q)] ∧
      run coreH s 16 =
        toBits (DHImpl.W P) ((P.g ^ val (s 12) % P.p) * val (s 10) ^ val (s 11) % P.p) := by
  have hf := DHImpl.valid_facts hv
  have hW := W_pos (P := P)
  have hne11 : s 11 ≠ [] := fun h0 => hW (by rw [← hb, h0]; rfl)
  have hne12 : s 12 ≠ [] := fun h0 => hW (by rw [← ha, h0]; rfl)
  simp only [coreH, run_seq]
  rw [run_map_ltP uL1_inj uL1_sc (by decide) s hB (by simp [show uL1 2 = 12 from rfl,
    show uL1 3 = 3 from rfl, hC.h3, ha]) (by rw [show uL1 2 = 12 from rfl]; exact hne12)]
  simp only [show uL1 0 = 13 from rfl, show uL1 2 = 12 from rfl, show uL1 3 = 3 from rfl, hC.h3,
    DHImpl.val_Qw hv]
  set s1 := Function.update s 13 [decide (val (s 12) < P.q)] with hs1
  rw [run_map_ltP uL2_inj uL2_sc (by decide) s1 (hB.update (by decide) _)
    (by simp [show uL2 2 = 11 from rfl, show uL2 3 = 3 from rfl, hs1, hC.h3, hb])
    (by rw [show uL2 2 = 11 from rfl]; simpa [hs1] using hne11)]
  simp only [show uL2 0 = 14 from rfl, show uL2 2 = 11 from rfl, show uL2 3 = 3 from rfl]
  have f11 : s1 11 = s 11 := by simp [hs1]
  have f3 : s1 3 = DHImpl.Qw P := by simp [hs1, hC.h3]
  rw [f11, f3, DHImpl.val_Qw hv]
  set s2 := Function.update s1 14 [decide (val (s 11) < P.q)] with hs2
  have hB2 : Blank19 s2 := (hB.update (by decide) _).update (by decide) _
  have hC2 : Consts P s2 := (hC.update (by decide) _).update (by decide) _
  rw [run_pow uG_inj uG_sc s2 hB2 P.p (by rw [show uG 3 = 5 from rfl, hC2.h5, DHImpl.val_Mw hv])
    (by rw [show uG 3 = 5 from rfl, hC2.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uG 1 = 6 from rfl, hC2.h6]; simp) (by rw [show uG 4 = 4 from rfl, hC2.h4]; simp)
    (by rw [show uG 1 = 6 from rfl, hC2.h6, DHImpl.val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by rw [show uG 4 = 4 from rfl, hC2.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uG 0 = 15 from rfl, show uG 1 = 6 from rfl, show uG 2 = 12 from rfl,
    show uG 4 = 4 from rfl, hC2.h4, hC2.h6, DHImpl.val_ONEw hv, DHImpl.val_Gw hv, one_mul,
    ← Nat.pow_mod]
  have g12 : s2 12 = s 12 := by simp [hs2, hs1]
  rw [g12]
  set s3 := Function.update s2 15 (toBits (DHImpl.W P) (P.g ^ val (s 12) % P.p)) with hs3
  have h3_5 : s3 5 = DHImpl.Mw P := by simp [hs3, hs2, hs1, hC.h5]
  have h3_10 : s3 10 = s 10 := by simp [hs3, hs2, hs1]
  have h3_11 : s3 11 = s 11 := by simp [hs3, hs2, hs1]
  have h3_15 : s3 15 = toBits (DHImpl.W P) (P.g ^ val (s 12) % P.p) := by simp [hs3]
  have hv15 : val (s3 15) = P.g ^ val (s 12) % P.p := by
    rw [h3_15, ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) (DHImpl.p_lt_W hv))]
  rw [run_pow uU_inj uU_sc s3 (hB2.update (by decide) _) P.p
    (by rw [show uU 3 = 5 from rfl, h3_5, DHImpl.val_Mw hv])
    (by rw [show uU 3 = 5 from rfl, h3_5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uU 1 = 10 from rfl, h3_10, hu]) (by rw [show uU 4 = 15 from rfl, h3_15]; simp)
    (by rw [show uU 1 = 10 from rfl, h3_10]; exact huv)
    (by rw [show uU 4 = 15 from rfl, hv15]; exact Nat.mod_lt _ (by omega))]
  simp only [show uU 0 = 16 from rfl, show uU 1 = 10 from rfl, show uU 2 = 11 from rfl,
    show uU 4 = 15 from rfl, h3_10, h3_11, hv15]
  refine ⟨by simp [hs3, hs2, hs1], by simp [hs3, hs2, hs1], by simp [hs3, hs2, hs1],
    by simp [hs3, hs2, hs1], by simp [hs3, hs2], by simp⟩

/-! ### The setup of `H` -/

theorem setup_H (Y M u : List Bool) (hY : Y.length = P.width) (hM : M.length = 2 * Sw P) :
    let s := run (setupH P secBits)
      (Function.update (inputStore 0 (encodeTuple [pwH P secBits, Y, M])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = Y ++ [false] ∧
      s 11 = M.drop (Sw P) ++ pad P (Sw P) ∧ s 12 = M.take (Sw P) ++ pad P (Sw P) := by
  intro s
  simp only [s, setupH, run_seq]
  have hI := init_setupC P (encodeTuple [pwH P secBits, Y, M]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pwH P secBits, Y, M])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  rw [run_skip s1 (pwH P secBits) _ (by rw [hI.t0, frame_append]) (FpwH P secBits) rfl]
  rw [run_rd (o := 10) (by decide) _ Y (encodeTuple [M]) _ (by simp [frame_append]) _ hY]
  rw [run_rd (o := 11) (by decide) _ M [] [] (by simp [frame_append, Prog.encodeTuple_nil]) _ hM]
  rw [NumberKit.run_moveN (by decide : (12 : Fin 42) ≠ 11), NumberKit.run_emitW (11 : Fin 42),
    NumberKit.run_emitW (12 : Fin 42)]
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12, b11]

/-! ### The output of `H` -/

theorem val_elt (hv : P.Valid) (γ : ℕ) : val (P.elt γ) = P.g ^ γ % P.p := by
  have hf := DHImpl.valid_facts hv
  rw [DLog.ZpParams.elt, bitsLE_eq_toBits, DLog.powMod_eq,
    ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) hf.2.2.2)]

theorem length_elt (γ : ℕ) : (P.elt γ).length = P.width := by
  simp [DLog.ZpParams.elt, DLog.bitsLE]

theorem take_pad {l : List Bool} (h : l.length = Sw P) : (l ++ pad P (Sw P)).take (Sw P) = l := by
  rw [List.take_append, List.take_of_length_le (le_of_eq h)]; simp [h]

theorem lo_eq (M : List Bool) : DLHash.lo P M = val (M.take (Sw P)) := cval_eq_val _
theorem hi_eq (M : List Bool) : DLHash.hi P M = val (M.drop (Sw P)) := cval_eq_val _

/-- **The output of `H`** on `(Λ, m) = (g^γ, m)`: the digest `DLHash.digest γ m`. -/
theorem out_H (hv : P.Valid) (γ : ℕ) (M u : List Bool) (hM : M.length = 2 * Sw P) :
    run (postH P) (run coreH (run (setupH P secBits)
      (Function.update (inputStore 0 (encodeTuple [pwH P secBits, P.elt γ, M])) 2 u))) 1 =
      MultiTapeTM.frame (DLHash.digest P γ M) := by
  have hf := DHImpl.valid_facts hv
  have hS := Sw_lt_W hv
  obtain ⟨hB, hC, h1, h10, h11, h12⟩ := setup_H (secBits := secBits) (P.elt γ) M u (length_elt γ) hM
  set s := run (setupH P secBits)
    (Function.update (inputStore 0 (encodeTuple [pwH P secBits, P.elt γ, M])) 2 u)
  have lt : (M.take (Sw P)).length = Sw P := by simp [hM]; omega
  have ld : (M.drop (Sw P)).length = Sw P := by simp [hM]; omega
  obtain ⟨c1, c11, c12, c13, c14, c16⟩ := run_coreH hv s hB hC
    (by rw [h10]; simp [length_elt, DHImpl.W])
    (by rw [h10, val_append_false, val_elt hv]; exact Nat.mod_lt _ (by omega))
    (by rw [h11]; exact length_pad_app ld hS.le) (by rw [h12]; exact length_pad_app lt hS.le)
  rw [h10, h11, h12, val_append_false, val_elt hv, val_pad_app, val_pad_app] at *
  rw [postH, run_ifBit, run_ifBit, c13, c14, DLHash.digest, lo_eq, hi_eq]
  by_cases hc : val (M.take (Sw P)) < P.q ∧ val (M.drop (Sw P)) < P.q
  · rw [if_pos hc, if_pos (by simp [hc.1]), if_pos (by simp [hc.2]),
      run_outC _ (by rw [c16]; simp [DHImpl.W]), c1, h1, c16, DHImpl.take_W, bitsLE_eq_toBits,
      NumberKit.frame_eq]
    have e : P.g ^ val (M.take (Sw P)) % P.p * (P.g ^ γ % P.p) ^ val (M.drop (Sw P)) % P.p =
        DLHash.hval P γ (val (M.take (Sw P))) (val (M.drop (Sw P))) := by
      rw [DLHash.hval, Nat.mod_mul_mod]
    rw [e]
    simp [frameBody, zpad, List.flatMap_append, List.append_assoc]
  · rw [if_neg hc]
    have hN : run (outN P) (run coreH s) 1 = MultiTapeTM.frame
        (false :: (M ++ List.replicate (DLHash.padLen P - 2 * DLHash.sw P) false)) := by
      rw [run_outN _ (by rw [c12]; simp [lt, pad]) (by rw [c11]; simp [ld, pad]),
        c1, h1, c12, c11, take_pad lt, take_pad ld, NumberKit.frame_eq, sw_eq]
      simp only [frameBody, zpad, List.cons_append, List.flatMap_cons, List.flatMap_append,
        List.nil_append, List.append_assoc, List.singleton_append]
      rw [← List.append_assoc (List.flatMap _ (M.take _)), ← List.flatMap_append,
        List.take_append_drop]
    split_ifs with ha hb
    · simp at ha hb; exact absurd ⟨ha, hb⟩ hc
    · exact hN
    · exact hN

/-! ### The output of `P` -/

/-- **The output of `P`** after the coins `u`: `Λ = P.elt γ`, `γ = val u mod q`. -/
theorem out_Set (hv : P.Valid) (x u : List Bool) :
    run (postSet P) (run coreP1 (run (setupC P) (Function.update (inputStore 0 x) 2 u))) 1 =
      encodeTuple [P.elt (val u % P.q)] := by
  have hI := init_setupC P x u
  rw [run_coreP1 hv _ hI.blank19 hI.consts, hI.t2]
  rw [postSet, run_outG (a := 11) (by decide) _ _ (by simp [DHImpl.W])]
  simp [hI.t1, DHImpl.take_W, DLog.ZpParams.elt, bitsLE_eq_toBits, DLog.powMod_eq,
    Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! ### Shapes -/

theorem pcount_moveN'' (o x : Fin 42) : ∀ n, pcount (moveN o x n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [moveN, pcount, pcount_moveN'' o x n]; ring

theorem length_frameBody (l : List Bool) : (frameBody l).length = 2 * l.length := by
  have h := Prog.length_frame l
  rw [NumberKit.frame_eq, List.length_append] at h
  simp at h; omega

theorem cf_ifBit {i : Fin 42} {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBit i p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨hp, hq⟩

theorem cf_frameMoveN (o x : Fin 42) (n : ℕ) : (frameMoveN o x n).CoinFree :=
  NumberKit.coinFree_frameMoveN o x n

variable (P secBits)

/-- A bound on the primitives of the coins and the setups. -/
def Ah : ℕ := 3 * t + FpwH P secBits + 20 * P.width + 10 * Sw P + 40

/-- A bound on the primitives of the outputs. -/
def Bh : ℕ := 10 * P.width + 20 * Sw P + 8 * DLHash.padLen P + 40

theorem lf_outC : (outC P).LoopFree := ⟨lf_emitW _ _, lf_frameMoveN _ _ _, lf_emitW _ _⟩
theorem lf_outN : (outN P).LoopFree :=
  ⟨lf_emitW _ _, lf_frameMoveN _ _ _, lf_frameMoveN _ _ _, lf_emitW _ _⟩
theorem cf_outC : (outC P).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frameMoveN _ _ _) (cf_emitW _ _))
theorem cf_outN : (outN P).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frameMoveN _ _ _) (cf_seq (cf_frameMoveN _ _ _) (cf_emitW _ _)))
theorem wf_outC : (outC P).WF := ⟨wf_emitW _ _, wf_frameMoveN _ _ _, wf_emitW _ _⟩
theorem wf_outN : (outN P).WF :=
  ⟨wf_emitW _ _, wf_frameMoveN _ _ _, wf_frameMoveN _ _ _, wf_emitW _ _⟩

theorem pcount_outC : pcount (outC P) ≤ 3 * P.width + 2 * DLHash.padLen P + 6 := by
  simp only [outC, pcount, pcount_emitW, pcount_frameMoveN, List.length_append, length_frameBody,
    zpad, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem pcount_outN : pcount (outN P) ≤ 6 * Sw P + 2 * DLHash.padLen P + 8 := by
  simp only [outN, pcount, pcount_emitW, pcount_frameMoveN, List.length_append, length_frameBody,
    zpad, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem shape_Set : Shape t (setupC P) coreP1 (postSet P) (Ah P secBits t) (Bh P) where
  lf_setup := lf_setupC P
  cf_setup := cf_setupC P
  wf_setup := wf_setupC P
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uA1_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreP1, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreP1, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by rw [pcount_setupC, Ah]; omega
  pc_post := by simp only [postSet, pcount_outG, Bh]; omega

theorem shape_H : Shape 0 (setupH P secBits) coreH (postH P) (Ah P secBits t) (Bh P) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _, lf_moveN _ _ _, lf_emitW _ _,
    lf_emitW _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _)
    (cf_seq (cf_moveN _ _ _) (cf_seq (cf_emitW _ _) (cf_emitW _ _))))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _, wf_moveN _ _ _, wf_emitW _ _,
    wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uL1_inj SchnorrM.wf_ltP, WF.map uL2_inj SchnorrM.wf_ltP, WF.map uG_inj ModArith.wf_powModP,
    WF.map uU_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreH, tbC, Prog.tbC_map, tbC_ltP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreH, tbD, Prog.tbD_map, tbD_ltP, ModArith.tbD_powModP]; omega
  lf_post := ⟨⟨lf_outC P, lf_outN P⟩, lf_outN P⟩
  cf_post := cf_ifBit (cf_ifBit (cf_outC P) (cf_outN P)) (cf_outN P)
  wf_post := ⟨⟨wf_outC P, wf_outN P⟩, wf_outN P⟩
  pc_pre := by
    have := len_pad P (Sw P)
    simp only [setupH, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, pcount_moveN'',
      pcount_emitW, List.length_nil, List.length_singleton, Ah]
    omega
  pc_post := by
    have := pcount_outC P
    have := pcount_outN P
    simp only [postH, pcount, Bh]
    omega

/-! ### The implementation -/

/-- **The implementation of `H_dl`**: `P` and `H` as tape programs with the bounded loader for
inputs of at most `nH` bits. -/
noncomputable def impl : Impl CRHash.sig where
  machine a :=
    if a = CRHash.Alg.setup then machB t (setupC P) coreP1 (postSet P) (nH P secBits)
    else machB 0 (setupH P secBits) coreH (postH P) (nH P secBits)
  deterministic a h := by
    fin_cases a
    · simp [CRHash.sig, CRHash.Alg.setup] at h
    · simpa [CRHash.Alg.setup] using deterministic_machB (shape_H P secBits t) _

variable {P secBits}

theorem m_setup : (impl P secBits t).machine CRHash.Alg.setup =
    machB t (setupC P) coreP1 (postSet P) (nH P secBits) := by
  simp [impl]

theorem m_hash : (impl P secBits t).machine CRHash.Alg.hash =
    machB 0 (setupH P secBits) coreH (postH P) (nH P secBits) := by
  simp [impl, CRHash.Alg.setup, CRHash.Alg.hash]

theorem out1_of_run_map {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) (μ : PMF (List Bool)) (y : List Bool → List Bool)
    (hlen : (sig a).outputs.length = 1)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = μ.map fun u => encodeTuple [y u]) :
    out1 im a pw xs = μ.map y := by
  simp only [out1, Impl.run, h, PMF.map_comp, hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (1 : ℕ) = [y u].length from rfl, decodeTuple_encodeTuple]
  rfl

/-- **The implementation has the `H_dl` laws** with the exponent sampler `expSampler q t`. -/
theorem laws (hv : P.Valid) :
    DLHash.Laws P secBits (impl P secBits t) (NumberKit.expSampler P.q t) where
  setup := by
    rw [CRHash.setup, out1_of_run_map (impl P secBits t) CRHash.Alg.setup _ _
      (BitString.uniformList t) (fun u => P.elt (val u % P.q)) rfl ?_]
    · exact DHImpl.map_coins t P.q P.elt
    · rw [m_setup, run_machB (shape_Set P secBits t)]
      congr 1
      funext u
      exact out_Set hv _ u
  hash := by
    intro γ _ m hm
    rw [sw_eq] at hm
    refine DHImpl.out1_of_run (impl P secBits t) CRHash.Alg.hash _ _ _ rfl ?_
    have hS := Sw_le hv
    have hlen : (encodeTuple [CRHash.paramsWord (DLHash.params P secBits), P.elt γ, m]).length ≤
        nH P secBits + 1 := by
      rw [nH, FpwH, pwH]
      simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
        length_elt, hm, List.length_nil]
      omega
    rw [m_hash, run_machB (shape_H P secBits t), BitString.uniformList_zero, PMF.pure_map,
      List.take_of_length_le hlen]
    congr 1
    rw [show encodeTuple [DLHash.digest P γ m] = MultiTapeTM.frame (DLHash.digest P γ m) by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]]
    exact out_H hv γ m [] hm

/-! ### The cost -/

theorem FpwH_eq : FpwH P secBits = 4 * secBits + 16 * Sw P + 4 * DLHash.padLen P + 15 := by
  simp [FpwH, pwH, CRHash.paramsWord, DLHash.params, encFinset, Prog.length_frame,
    Prog.encodeTuple_cons, Prog.encodeTuple_nil, unary, DLHash.sw, Sw]
  ring

theorem size_coreH : coreH.size ≤ 62000 := by
  simp only [coreH, Prog.size, Prog.size_map, size_ltP, (ModArith.bounds_powModP 0).2.2]; omega

/-- The constant of the cost bound. -/
def costC : ℕ := 2 * 8018 * 200 ^ 4 + 2 * 1038 * 3 ^ 42 * 70000 ^ 2

/-- **The cost of the implementation** is at most `costC · (w + t + λ + 1)^4`. -/
theorem cost_le (hv : P.Valid) : CRHash.cost (impl P secBits t) ≤
    costC * (P.width + t + secBits + 1) ^ 4 := by
  set X := P.width + t + secBits + 1 with hX
  have hF := FpwH_eq (P := P) (secBits := secBits)
  have hS := Sw_le hv
  have hpad : DLHash.padLen P ≤ P.width + 2 * Sw P := by
    unfold DLHash.padLen; exact max_le (by omega) (by rw [sw_eq]; omega)
  have hY : nH P secBits + Ah P secBits t + Bh P + 2 ≤ 200 * X := by
    simp only [nH, Ah, Bh]; omega
  have hZ : 60 * Ah P secBits t + 60 * Bh P + 62000 + nH P secBits + 5 ≤ 70000 * X := by
    simp only [nH, Ah, Bh]; omega
  have c1 := mach_cost_le (shape_Set P secBits t) size_coreP1 _ _ _ hY hZ
  have c2 := mach_cost_le (shape_H P secBits t) size_coreH _ _ _ hY hZ
  rw [CRHash.cost, m_setup, m_hash]
  have p1 : (200 * X) ^ 4 = 200 ^ 4 * X ^ 4 := by ring
  have p2 : (70000 * X) ^ 2 ≤ 70000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (70000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (70000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c1 c2
  unfold costC
  nlinarith

/-- **`Foundations.DLHash.machines_exist`**, proved: explicit machines with the `H_dl` laws and
cost at most `costC · (w + t + λ + 1)^4`. -/
theorem machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits t : ℕ), P.Valid →
      ∃ impl : Impl CRHash.sig,
        DLHash.Laws P secBits impl (NumberKit.expSampler P.q t) ∧
        CRHash.cost impl ≤ C * (P.width + t + secBits + 1) ^ d :=
  ⟨costC, 4, fun P secBits t hv => ⟨impl P secBits t, laws t hv, cost_le t hv⟩⟩

end Foundations.DLHashMach
