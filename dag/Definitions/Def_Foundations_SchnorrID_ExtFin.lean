import Definitions.Def_Foundations_SchnorrID_ClosedSim
import Definitions.Def_Foundations_Schnorr_Machines

/-!
# Schnorr identification: the extraction finisher of the closed two-pass simulator

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760), equation (19.3): from two accepting
conversations with the same commitment and distinct challenges, `Δα / Δc` in `Z_q` is the secret.
`Def_Foundations_SchnorrID_ClosedSim` asks for a **finisher** `F` (`SchnorrID.FinSpec P ℓ F`): on
`encodeTuple [o, o']` where `o, o'` decode (`wdec`) to good won data `(c, z)`, `(c', z')`
(`ℓ`-bit challenges, `z = sc a`, `z' = sc a'` with `a, a' < q`) and `c ≠ c'`, `F` outputs
`extWord P c z c' z'` with probability `1`. This file builds `F` and proves
`Foundations.SchnorrID.extFinisher_exists` (`extFinisher_exists'`).

## The machine (`finM P ℓ`)

A 42-tape machine of the shape of Schnorr's Sigma machines (`SchnorrM.machB`: bounded loader, no
coins, loop-free setup, arithmetic core, loop-free output) with

* **setup** `setupF`: the constants (`setupC`); unframe the two outer frames (each of the known
  length `2ℓ + 2S + 2`, `S = Sw P`) onto the registers `17`, `18`; then read
  `12 := c ++ 0…`, `10 := z ++ 0…` from `17` and `13 := c'`, `11 := z'` from `18` — exactly the
  register contents of `SchnorrM.setupE` (which instead reads a flat tuple with the parameter word);
* **core** `SchnorrM.coreE` (Fermat inverse modulo `q`; its value is `ext_value`);
* **output** `postF`: move the first `S` bits of register `15` onto the output tape, unframed (the
  output word must be `extWord` itself, `sc (Δα / Δc)`).

The input of the good case has exactly `nF = 8ℓ + 8S + 10` bits, so the bounded loader keeps it
whole. No checked parsing is needed: `FinSpec` only constrains the output on good inputs.

## Cost

`cost F ≤ costF · (w + ℓ + 1)^4` with
`costF = 8018 · 60^4 + 1038 · 3^42 · 65000^2` (`cost_finM`), from `SchnorrM.mach_cost_le` with
`Y = 60 X`, `Z = 65000 X`, `X = w + ℓ + 1`. No security parameter enters.
-/

namespace Foundations
namespace SchnorrID
namespace ExtFin

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

/-! ### Decoding the won data -/

/-- A word decoded as a tuple is the encoding of that tuple. -/
theorem decodeArgs_some' {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : xs.length = n ∧ encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hw
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hw

/-- A word with won data `(c, z)` is `encodeTuple [c, z]`. -/
theorem eq_of_wdec {o c z : List Bool} (h : wdec o = some (c, z)) : o = encodeTuple [c, z] := by
  unfold wdec at h
  split at h
  · rename_i c' z' hd
    obtain ⟨-, he⟩ := decodeArgs_some' hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact he.symm
  · simp at h

/-! ### Moves -/

theorem lf_moveN' (o x : Fin 42) : ∀ n, (NumberKit.moveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_moveN' o x n⟩

theorem pcount_moveN' (o x : Fin 42) : ∀ n, pcount (NumberKit.moveN o x n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [NumberKit.moveN, pcount, pcount_moveN' o x n]; ring

/-- Read the frame of `v` (of length `m`) from tape `x` onto the end of tape `o`. -/
theorem run_unf {o x : Fin 42} (hox : o ≠ x) (s : Store 42) (v r : List Bool)
    (h : s x = MultiTapeTM.frame v ++ r) (m : ℕ) (hm : v.length = m) :
    run (unframeN o x m) s = Function.update (Function.update s o (s o ++ v)) x r := by
  subst hm; exact run_unframeN hox v r s h

/-! ### The machine -/

variable (P : DLog.ZpParams) (ℓ : ℕ)

/-- The length of `encodeTuple [c, z]` for an `ℓ`-bit `c` and an `S`-bit `z`. -/
def Wl : ℕ := 2 * ℓ + 2 * Sw P + 2

/-- The input length of the good case: `encodeTuple [o, o']` with `|o| = |o'| = Wl`. -/
def nF : ℕ := 4 * Wl P ℓ + 2

/-- The constants; `17 := o`, `18 := o'`; `12 := c ++ 0…`, `10 := z ++ 0…` from `17`;
`13 := c'`, `11 := z'` from `18`. -/
def setupF : Prog 42 :=
  setupC P ⨾ unframeN 17 0 (Wl P ℓ) ⨾ unframeN 18 0 (Wl P ℓ) ⨾ unframeN 12 17 ℓ ⨾
    NumberKit.emitW 12 (pad P ℓ) ⨾ unframeN 10 17 (Sw P) ⨾ NumberKit.emitW 10 (pad P (Sw P)) ⨾
    unframeN 13 18 ℓ ⨾ unframeN 11 18 (Sw P)

/-- Output the first `S` bits of register `15`, unframed. -/
def postF : Prog 42 := NumberKit.moveN 1 15 (Sw P)

/-- **The finisher**. -/
noncomputable def finM : Machine := machB 0 (setupF P ℓ) coreE (postF P) (nF P ℓ)

/-- A bound on the primitives of the setup. -/
def Af : ℕ := 40 * (P.width + ℓ + 1)
/-- A bound on the primitives of the output. -/
def Bf : ℕ := 3 * (P.width + 1)

theorem shape_F (hv : P.Valid) : Shape 0 (setupF P ℓ) coreE (postF P) (Af P ℓ) (Bf P) where
  lf_setup := ⟨lf_setupC P, lf_unframeN _ _ _, lf_unframeN _ _ _, lf_unframeN _ _ _, lf_emitW _ _,
    lf_unframeN _ _ _, lf_emitW _ _, lf_unframeN _ _ _, lf_unframeN _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_unframeN _ _ _) (cf_seq (cf_unframeN _ _ _)
    (cf_seq (cf_unframeN _ _ _) (cf_seq (cf_emitW _ _) (cf_seq (cf_unframeN _ _ _)
      (cf_seq (cf_emitW _ _) (cf_seq (cf_unframeN _ _ _) (cf_unframeN _ _ _))))))))
  wf_setup := ⟨wf_setupC P, wf_unframeN _ _ _, wf_unframeN _ _ _, wf_unframeN _ _ _,
    NumberKit.wf_emitW _ _, wf_unframeN _ _ _, NumberKit.wf_emitW _ _, wf_unframeN _ _ _,
    wf_unframeN _ _ _⟩
  ng_core := (shape_E P ⟨0, 0⟩ 0).ng_core
  wf_core := (shape_E P ⟨0, 0⟩ 0).wf_core
  tbC_core := (shape_E P ⟨0, 0⟩ 0).tbC_core
  tbD_core := (shape_E P ⟨0, 0⟩ 0).tbD_core
  lf_post := lf_moveN' _ _ _
  cf_post := NumberKit.coinFree_moveN _ _ _
  wf_post := NumberKit.wf_moveN _ _ _
  pc_pre := by
    have := len_pad P (Sw P)
    have := len_pad P ℓ
    have := Sw_le hv
    simp only [setupF, pcount, pcount_setupC, pcount_unframeN, pcount_emitW, Af, Wl]
    omega
  pc_post := by
    have := Sw_le hv
    simp only [postF, pcount_moveN', Bf]
    omega

/-! ### The run on good inputs -/

variable {P}

/-- `coreE` leaves the output tape alone. -/
theorem coreE_one (s : Store 42) : run coreE s 1 = s 1 := by
  simp only [coreE, run_seq]
  rw [run_map_other uE6_inj _ _ (by decide), run_map_other uE5_inj _ _ (by decide),
    run_map_other uE4_inj _ _ (by decide), run_map_other uE3_inj _ _ (by decide),
    run_map_other uE2_inj _ _ (by decide), run_map_other uE1_inj _ _ (by decide)]

/-- The register `15` after `coreE`: `Δα · Δc^{q−2} mod q` on `W` bits. -/
theorem core_E15 (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hz : (s 10).length = DHImpl.W P) (hzv : val (s 10) < P.q)
    (hc : (s 12).length = DHImpl.W P) (hcv : val (s 12) < P.q) :
    run coreE s 15 = toBits (DHImpl.W P)
      ((val (s 10) + (P.q - 1) * val (s 11) % P.q) % P.q *
        ((val (s 12) + (P.q - 1) * val (s 13) % P.q) % P.q) ^ (P.q - 2) % P.q % P.q) := by
  have hq := (DHImpl.valid_facts hv).2.1
  have hqW := q_lt_W hv
  have vm : ∀ n, val (toBits (DHImpl.W P) (n % P.q)) = n % P.q := fun n =>
    ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) hqW)
  have lW : ∀ n, (toBits (DHImpl.W P) n).length = DHImpl.W P := fun n => length_toBits _ _
  have q1 : val (QM1w P) = P.q - 1 := val_QM1w hv
  simp only [coreE, run_seq]
  -- 14 := (q-1) c'
  rw [run_mulq hv uE1_inj uE1_sc rfl s hB hC (by rw [show uE1 1 = 7 from rfl, hC.h7, QM1w, lW])
    (by rw [show uE1 1 = 7 from rfl, hC.h7, q1]; omega)]
  simp only [show uE1 0 = 14 from rfl, show uE1 1 = 7 from rfl, show uE1 2 = 13 from rfl, hC.h7, q1]
  set s1 := Function.update s 14 (toBits (DHImpl.W P) ((P.q - 1) * val (s 13) % P.q)) with hs1
  have hB1 : Blank19 s1 := hB.update (by decide) _
  have hC1 : Consts P s1 := hC.update (by decide) _
  -- 15 := c + [14]
  rw [run_addq hv uE2_inj uE2_sc rfl s1 hB1 hC1 (by simp [show uE2 1 = 12 from rfl, hs1, hc])
    (by simp [show uE2 2 = 14 from rfl, hs1, lW]) (by simp [show uE2 1 = 12 from rfl, hs1, hcv])
    (by rw [show uE2 2 = 14 from rfl, hs1, Function.update_self, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE2 0 = 15 from rfl, show uE2 1 = 12 from rfl, show uE2 2 = 14 from rfl]
  have e12 : s1 12 = s 12 := by simp [hs1]
  have e14 : s1 14 = toBits (DHImpl.W P) ((P.q - 1) * val (s 13) % P.q) := by simp [hs1]
  rw [e12, e14, vm]
  set D := (val (s 12) + (P.q - 1) * val (s 13) % P.q) % P.q with hD
  set s2 := Function.update s1 15 (toBits (DHImpl.W P) D) with hs2
  have hB2 : Blank19 s2 := hB1.update (by decide) _
  have hC2 : Consts P s2 := hC1.update (by decide) _
  -- 16 := (q-1) z'
  rw [run_mulq hv uE3_inj uE3_sc rfl s2 hB2 hC2 (by rw [show uE3 1 = 7 from rfl, hC2.h7, QM1w, lW])
    (by rw [show uE3 1 = 7 from rfl, hC2.h7, q1]; omega)]
  simp only [show uE3 0 = 16 from rfl, show uE3 1 = 7 from rfl, show uE3 2 = 11 from rfl, hC2.h7, q1]
  have e11 : s2 11 = s 11 := by simp [hs2, hs1]
  rw [e11]
  set s3 := Function.update s2 16 (toBits (DHImpl.W P) ((P.q - 1) * val (s 11) % P.q)) with hs3
  have hB3 : Blank19 s3 := hB2.update (by decide) _
  have hC3 : Consts P s3 := hC2.update (by decide) _
  -- 14 := z + [16]
  rw [run_addq hv uE4_inj uE4_sc rfl s3 hB3 hC3 (by simp [show uE4 1 = 10 from rfl, hs3, hs2, hs1, hz])
    (by simp [show uE4 2 = 16 from rfl, hs3, lW]) (by simp [show uE4 1 = 10 from rfl, hs3, hs2, hs1, hzv])
    (by rw [show uE4 2 = 16 from rfl, hs3, Function.update_self, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE4 0 = 14 from rfl, show uE4 1 = 10 from rfl, show uE4 2 = 16 from rfl]
  have e10 : s3 10 = s 10 := by simp [hs3, hs2, hs1]
  have e16 : s3 16 = toBits (DHImpl.W P) ((P.q - 1) * val (s 11) % P.q) := by simp [hs3]
  rw [e10, e16, vm]
  set A := (val (s 10) + (P.q - 1) * val (s 11) % P.q) % P.q with hA
  set s4 := Function.update s3 14 (toBits (DHImpl.W P) A) with hs4
  have hB4 : Blank19 s4 := hB3.update (by decide) _
  have hC4 : Consts P s4 := hC3.update (by decide) _
  have f15 : s4 15 = toBits (DHImpl.W P) D := by simp [hs4, hs3, hs2]
  -- 16 := [15]^(q-2)
  rw [run_pow uE5_inj uE5_sc s4 hB4 P.q (by rw [show uE5 3 = 3 from rfl, hC4.h3, DHImpl.val_Qw hv])
    (by rw [show uE5 3 = 3 from rfl, hC4.h3]; simp) (two_q_le hv)
    (by rw [show uE5 1 = 15 from rfl, f15, lW]) (by rw [show uE5 4 = 4 from rfl, hC4.h4]; simp)
    (by rw [show uE5 1 = 15 from rfl, f15, hD, vm]; exact Nat.mod_lt _ (by omega))
    (by rw [show uE5 4 = 4 from rfl, hC4.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uE5 0 = 16 from rfl, show uE5 1 = 15 from rfl, show uE5 2 = 8 from rfl,
    show uE5 4 = 4 from rfl, hC4.h4, hC4.h8, f15, DHImpl.val_ONEw hv, val_QM2w hv, one_mul]
  rw [hD, vm, ← hD]
  set s5 := Function.update s4 16 (toBits (DHImpl.W P) (D ^ (P.q - 2) % P.q)) with hs5
  have f14 : s5 14 = toBits (DHImpl.W P) A := by simp [hs5, hs4]
  -- 15 := [14] · [16]
  rw [run_mulq hv uE6_inj uE6_sc rfl s5 (hB4.update (by decide) _) (hC4.update (by decide) _)
    (by rw [show uE6 1 = 14 from rfl, f14, lW])
    (by rw [show uE6 1 = 14 from rfl, f14, hA, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE6 0 = 15 from rfl, show uE6 1 = 14 from rfl, show uE6 2 = 16 from rfl, f14]
  rw [hA, vm, ← hA, show s5 16 = toBits (DHImpl.W P) (D ^ (P.q - 2) % P.q) by simp [hs5], vm]
  simp

/-- **The setup on a good input**: the registers of `coreE`. -/
theorem setup_F (C Z C' Z' : List Bool) (hC : C.length = ℓ) (hZ : Z.length = Sw P)
    (hC' : C'.length = ℓ) (hZ' : Z'.length = Sw P) :
    let s := run (setupF P ℓ) (Function.update (inputStore 0
      (encodeTuple [encodeTuple [C, Z], encodeTuple [C', Z']])) 2 [])
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = Z ++ pad P (Sw P) ∧ s 11 = Z' ∧
      s 12 = C ++ pad P ℓ ∧ s 13 = C' := by
  intro s
  simp only [s, setupF, run_seq]
  have hI := init_setupC P (encodeTuple [encodeTuple [C, Z], encodeTuple [C', Z']]) []
  set s1 := run (setupC P) (Function.update (inputStore 0
    (encodeTuple [encodeTuple [C, Z], encodeTuple [C', Z']])) 2 [])
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  have b13 := hI.blank 13 (by decide)
  have b17 := hI.blank 17 (by decide)
  have b18 := hI.blank 18 (by decide)
  have hl : ∀ (a b : List Bool), a.length = ℓ → b.length = Sw P →
      (encodeTuple [a, b]).length = Wl P ℓ := by
    intro a b ha hb
    simp [Wl, frame_append, Prog.encodeTuple_nil, ha, hb]; ring
  rw [run_unf (o := 17) (x := 0) (by decide) s1 (encodeTuple [C, Z])
    (encodeTuple [encodeTuple [C', Z']]) (by rw [hI.t0, frame_append]) _ (hl C Z hC hZ)]
  rw [run_unf (o := 18) (x := 0) (by decide) _ (encodeTuple [C', Z']) []
    (by simp [frame_append, Prog.encodeTuple_nil]) _ (hl C' Z' hC' hZ')]
  rw [run_unf (o := 12) (x := 17) (by decide) _ C (encodeTuple [Z])
    (by simp [b17, frame_append]) _ hC]
  rw [NumberKit.run_emitW 12]
  rw [run_unf (o := 10) (x := 17) (by decide) _ Z []
    (by simp [frame_append, Prog.encodeTuple_nil]) _ hZ]
  rw [NumberKit.run_emitW 10]
  rw [run_unf (o := 13) (x := 18) (by decide) _ C' (encodeTuple [Z'])
    (by simp [b18, frame_append]) _ hC']
  rw [run_unf (o := 11) (x := 18) (by decide) _ Z' []
    (by simp [frame_append, Prog.encodeTuple_nil]) _ hZ']
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    have : j ≠ 13 := by rintro rfl; simp at hj
    have : j ≠ 17 := by rintro rfl; simp at hj
    have : j ≠ 18 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]
  · simp [b13]

/-- **The finisher's law on good inputs**. -/
theorem run_finM (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (c c' : List Bool) (a a' : ℕ)
    (ha : a < P.q) (ha' : a' < P.q) (hc : c.length = ℓ) (hc' : c'.length = ℓ) (hne : c ≠ c') :
    (finM P ℓ).run (encodeTuple [encodeTuple [c, Schnorr.sc P a], encodeTuple [c', Schnorr.sc P a']]) =
      PMF.pure (Schnorr.sc P (Schnorr.exw P a a' (Schnorr.cval c) (Schnorr.cval c'))) := by
  have hSW := Sw_lt_W hv
  have hlW : ℓ < DHImpl.W P := chal_lt_W ⟨0, ℓ⟩ hv hcq
  rw [finM, run_machB (shape_F P ℓ hv), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (by
      simp [nF, Wl, frame_append, Prog.encodeTuple_nil, hc, hc', length_sc]; omega)]
  congr 1
  obtain ⟨hB, hC, h1, h10, h11, h12, h13⟩ := setup_F ℓ c (Schnorr.sc P a) c' (Schnorr.sc P a')
    hc (length_sc a) hc' (length_sc a')
  set s := run (setupF P ℓ) (Function.update (inputStore 0
    (encodeTuple [encodeTuple [c, Schnorr.sc P a], encodeTuple [c', Schnorr.sc P a']])) 2 [])
  have hcv : val c < P.q := lt_of_lt_of_le (hc ▸ val_lt c) hcq
  have h15 := core_E15 hv s hB hC (by rw [h10]; exact length_pad_app (length_sc a) hSW.le)
    (by rw [h10, val_pad_app, val_sc hv ha]; exact ha)
    (by rw [h12]; exact length_pad_app hc hlW.le) (by rw [h12, val_pad_app]; exact hcv)
  rw [h10, h11, h12, h13, val_pad_app, val_pad_app, val_sc hv ha, val_sc hv ha',
    ext_value ⟨0, ℓ⟩ hv hcq hc hc' hne] at h15
  rw [postF, NumberKit.run_moveN (by decide), Function.update_of_ne (by decide),
    Function.update_self, coreE_one, h1, h15, take_Sw hv, ← sc_eq]
  simp

/-- **`finM` is a finisher** (`FinSpec`). -/
theorem finSpec_finM (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) : FinSpec P ℓ (finM P ℓ) := by
  intro o o' c z c' z' ho ho' hg hg' hne
  obtain ⟨hcl, a, haq, rfl⟩ := hg
  obtain ⟨hcl', a', haq', rfl⟩ := hg'
  rw [eq_of_wdec ho, eq_of_wdec ho', run_finM ℓ hv hcq c c' a a' haq haq' hcl hcl' hne, extWord,
    scDec_sc haq, scDec_sc haq']
  simp

/-! ### The cost -/

/-- The constant of the cost bound. -/
def costF : ℕ := 8018 * 60 ^ 4 + 1038 * 3 ^ 42 * 65000 ^ 2

theorem cost_finM (hv : P.Valid) : (finM P ℓ).cost ≤ costF * (P.width + ℓ + 1) ^ 4 := by
  set X := P.width + ℓ + 1 with hX
  have hS := Sw_le hv
  have hY : nF P ℓ + Af P ℓ + Bf P + 2 ≤ 60 * X := by
    simp only [nF, Wl, Af, Bf]; omega
  have hZ : 60 * Af P ℓ + 60 * Bf P + 62000 + nF P ℓ + 5 ≤ 65000 * X := by
    simp only [nF, Wl, Af, Bf]; omega
  have c1 := mach_cost_le (shape_F P ℓ hv) size_coreE _ _ _ hY hZ
  rw [Machine.cost, finM]
  have p1 : (60 * X) ^ 4 = 60 ^ 4 * X ^ 4 := by ring
  have p2 : (65000 * X) ^ 2 ≤ 65000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (65000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (65000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c1
  unfold costF
  nlinarith

end ExtFin

open SigabaNeo in
/-- **`Foundations.SchnorrID.extFinisher_exists`**, proved: the finisher `ExtFin.finM` with cost at
most `costF · (w + ℓ + 1)^4`. -/
theorem extFinisher_exists' :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (ℓ : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ F : Machine, F.cost ≤ K * (P.width + ℓ + 1) ^ e ∧ FinSpec P ℓ F :=
  ⟨ExtFin.costF, 4, fun P ℓ hv hcq =>
    ⟨ExtFin.finM P ℓ, ExtFin.cost_finM ℓ hv, ExtFin.finSpec_finM ℓ hv hcq⟩⟩

end SchnorrID
end Foundations
