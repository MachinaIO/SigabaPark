import Definitions.Def_Foundations_Impl_DLHash
import Definitions.Def_Foundations_Schnorr_Machines

/-!
# The extraction machine of the `H_dl` reduction (Fact 10.3)

Boneh–Shoup (v0.6), Fact 10.3 and Theorem 10.4 (pp. 414–415): from a collision
`(α, β) ≠ (α', β')` of `H_dl(α, β) = g^α u^β`, `Dlog_g u = (α − α')/(β' − β)` in `Z_q`.

This file builds the last stage `Post` of the DL attacker `B = Pre ⨟ (A ⨟ Post)` of
`Def_Foundations_Impl_DLHash` as an explicit machine, `postM P`, and proves
`DLHash.PostSpec P (postM P)` (`postSpec`): on `encodeTuple [m₀, m₁]` with `2S`-bit messages
whose halves are below `q` and `hi m₀ ≠ hi m₁`, it outputs the `S`-bit word of
`(lo m₀ − lo m₁) · (hi m₁ − hi m₀)^{q−2} mod q` (`ext_value`: the inverse by Fermat), the
`GroupDesc.encScalar` of `DLHash.xval P m₀ m₁`.

It reuses Schnorr's machines (`Def_Foundations_Schnorr_Machines`): the 42-tape shape
`SchnorrM.machB 0 setup core post n` (bounded loader, no coins), the constants `setupC`, the
reader `rd`, and the arithmetic core `coreE` of Schnorr's extractor, which computes
`([10] + (q−1)[11]) · ([12] + (q−1)[13])^{q−2} mod q` into register `15` (`out_core_E`).

* `setupX`: constants; read `m₀` onto tape `17` and split it, `10 := lo-half ‖ 0…` (padded to
  `W = w + 1` bits), `13 := hi-half`; read `m₁` onto `18`, `11 := lo-half`,
  `12 := hi-half ‖ 0…`.
* `coreE` (Schnorr's extractor core), then `postX`: move the low `S` bits of register `15` to the
  output tape, unframed (`moveN`).

The input bound is `n = 8S + 2 = |encodeTuple [m₀, m₁]|`. The cost of `postM P` enters the
reduction factor `DLHash.factor P λ (postM P)`; it is polynomial in `w` (the same shape as
Schnorr's machines, `SchnorrM.SchnorrImpl.mach_cost_le`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.DLHashM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl NumberKit
open scoped ENNReal

variable {k : ℕ}

theorem lf_moveN (o x : Fin k) : ∀ n, (NumberKit.moveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_moveN o x n⟩

theorem cf_moveN (o x : Fin k) (n : ℕ) : (NumberKit.moveN o x n).CoinFree := coinFree_moveN o x n

variable (P : DLog.ZpParams)

/-- Constants; `17 := m₀`, `10 := lo m₀ ‖ 0…`, `13 := hi m₀`; `18 := m₁`, `11 := lo m₁`,
`12 := hi m₁ ‖ 0…`. -/
def setupX : Prog 42 :=
  setupC P ⨾ rd 17 (2 * Sw P) [] ⨾ moveN 10 17 (Sw P) ⨾ emitW 10 (pad P (Sw P)) ⨾
    moveN 13 17 (Sw P) ⨾ rd 18 (2 * Sw P) [] ⨾ moveN 11 18 (Sw P) ⨾ moveN 12 18 (Sw P) ⨾
    emitW 12 (pad P (Sw P))

/-- Output the low `S` bits of register `15`, unframed. -/
def postX : Prog 42 := moveN 1 15 (Sw P)

/-- The input bound: `|encodeTuple [m₀, m₁]| = 8S + 2`. -/
def nX : ℕ := 8 * Sw P + 2

/-- The primitive bound of the setup. -/
def AX : ℕ := pcount (setupX P) + 1

/-- The primitive bound of the output. -/
def BX : ℕ := pcount (postX P)

theorem shape_X : Shape 0 (setupX P) coreE (postX P) (AX P) (BX P) where
  lf_setup := ⟨lf_setupC P, lf_rd _ _ _, lf_moveN _ _ _, lf_emitW _ _, lf_moveN _ _ _, lf_rd _ _ _,
    lf_moveN _ _ _, lf_moveN _ _ _, lf_emitW _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_rd _ _ _) (cf_seq (cf_moveN _ _ _)
    (cf_seq (cf_emitW _ _) (cf_seq (cf_moveN _ _ _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_moveN _ _ _)
      (cf_seq (cf_moveN _ _ _) (cf_emitW _ _))))))))
  wf_setup := ⟨wf_setupC P, wf_rd _ _ _, wf_moveN _ _ _, wf_emitW _ _, wf_moveN _ _ _, wf_rd _ _ _,
    wf_moveN _ _ _, wf_moveN _ _ _, wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uE1_inj ModArith.wf_mulModP, WF.map uE2_inj ModArith.wf_addModP,
    WF.map uE3_inj ModArith.wf_mulModP, WF.map uE4_inj ModArith.wf_addModP,
    WF.map uE5_inj ModArith.wf_powModP, WF.map uE6_inj ModArith.wf_mulModP⟩
  tbC_core := by
    simp only [coreE, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP, ModArith.tbC_powModP]
    omega
  tbD_core := by
    simp only [coreE, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP, ModArith.tbD_powModP]
    omega
  lf_post := lf_moveN _ _ _
  cf_post := cf_moveN _ _ _
  wf_post := wf_moveN _ _ _
  pc_pre := by simp only [AX]; omega
  pc_post := le_rfl

/-- **The extraction machine** `Post` of the `H_dl` reduction. -/
noncomputable def postM : Machine := machB 0 (setupX P) coreE (postX P) (nX P)

variable {P}

theorem sw_eq : DLHash.sw P = Sw P := rfl

/-- The state after the setup on a well-formed input. -/
theorem setup_X (m₀ m₁ : List Bool) (h₀ : m₀.length = 2 * Sw P) (h₁ : m₁.length = 2 * Sw P) :
    let s := run (setupX P) (Function.update (inputStore 0 (encodeTuple [m₀, m₁])) 2 [])
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = m₀.take (Sw P) ++ pad P (Sw P) ∧
      s 11 = m₁.take (Sw P) ∧ s 12 = m₁.drop (Sw P) ++ pad P (Sw P) ∧ s 13 = m₀.drop (Sw P) := by
  intro s
  simp only [s, setupX, run_seq]
  have hI := init_setupC P (encodeTuple [m₀, m₁]) []
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [m₀, m₁])) 2 [])
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  have b13 := hI.blank 13 (by decide)
  have b17 := hI.blank 17 (by decide)
  have b18 := hI.blank 18 (by decide)
  rw [run_rd (o := 17) (by decide) s1 m₀ (encodeTuple [m₁]) [] (by rw [hI.t0, frame_append]) _ h₀]
  rw [NumberKit.run_moveN (by decide : (10 : Fin 42) ≠ 17), NumberKit.run_emitW (10 : Fin 42),
    NumberKit.run_moveN (by decide : (13 : Fin 42) ≠ 17)]
  rw [run_rd (o := 18) (by decide) _ m₁ [] [] (by simp [frame_append, Prog.encodeTuple_nil]) _ h₁]
  rw [NumberKit.run_moveN (by decide : (11 : Fin 42) ≠ 18),
    NumberKit.run_moveN (by decide : (12 : Fin 42) ≠ 18), NumberKit.run_emitW (12 : Fin 42)]
  have hB := hI.blank19
  have hCs := hI.consts
  have hd : (m₀.drop (Sw P)).take (Sw P) = m₀.drop (Sw P) :=
    List.take_of_length_le (by simp [h₀]; omega)
  have hd' : (m₁.drop (Sw P)).take (Sw P) = m₁.drop (Sw P) :=
    List.take_of_length_le (by simp [h₁]; omega)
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
  · simp [b10, b17]
  · simp [b11, b18]
  · simp [b12, b18, hd']
  · simp [b13, b17, hd]

theorem cast_qm1' (q : ℕ) (hq : 1 ≤ q) : ((q - 1 : ℕ) : ZMod q) = -1 := by
  rw [Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The computed value is `(a − a')/(c − c')` in `Z_q` when `c ≠ c'` are below `q`. -/
theorem ext_value' (hv : P.Valid) {a a' c c' : ℕ} (hc : c < P.q) (hc' : c' < P.q) (hne : c ≠ c') :
    (a + (P.q - 1) * a' % P.q) % P.q * ((c + (P.q - 1) * c' % P.q) % P.q) ^ (P.q - 2) % P.q % P.q =
      Schnorr.exw P a a' c c' := by
  have := Schnorr.fact_q hv
  have hq := hv.2.1.one_lt
  have hcne : (c : ZMod P.q) - c' ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h0
    exact hne h0
  rw [Schnorr.exw, Nat.mod_mod, ← ZMod.val_natCast]
  congr 1
  push_cast [ZMod.natCast_mod]
  rw [cast_qm1' _ (by omega), ← fermat_inv hcne]
  ring

theorem val_take_hi_lt (m : List Bool) (h : Schnorr.cval m < P.q) : val m < P.q := by
  rwa [← cval_eq_val]

/-- The run of the core and the output on the state after the setup (the proof of
`SchnorrM.SchnorrImpl.out_core_E`, with the unframed output `postX`). -/
theorem out_X (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hz : (s 10).length = DHImpl.W P) (hzv : val (s 10) < P.q)
    (hc : (s 12).length = DHImpl.W P) (hcv : val (s 12) < P.q) :
    run (postX P) (run coreE s) 1 = s 1 ++ toBits (Sw P)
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
  rw [postX, NumberKit.run_moveN (by decide)]
  simp [hs5, hs4, hs3, hs2, hs1, take_Sw hv]

theorem len_input {m₀ m₁ : List Bool} (h₀ : m₀.length = 2 * Sw P) (h₁ : m₁.length = 2 * Sw P) :
    (encodeTuple [m₀, m₁]).length ≤ nX P + 1 := by
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, h₀, h₁, nX]
  omega

/-- **The extraction machine meets `PostSpec`**: on a collision-shaped pair it outputs the
scalar word of `(lo m₀ − lo m₁)/(hi m₁ − hi m₀)`. -/
theorem postSpec (hv : P.Valid) : DLHash.PostSpec P (postM P) := by
  intro m₀ m₁ h₀ h₁ ha hb ha' hb' hbne
  rw [sw_eq] at h₀ h₁
  have hS := Sw_lt_W hv
  rw [postM, run_machB (shape_X P), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (len_input h₀ h₁)]
  congr 1
  obtain ⟨hB, hC, h1, h10, h11, h12, h13⟩ := setup_X m₀ m₁ h₀ h₁
  have lt0 : (m₀.take (Sw P)).length = Sw P := by simp [h₀]; omega
  have ld1 : (m₁.drop (Sw P)).length = Sw P := by simp [h₁]; omega
  rw [out_X hv _ hB hC (by rw [h10]; exact length_pad_app lt0 hS.le)
    (by rw [h10, val_pad_app, ← cval_eq_val]; exact ha)
    (by rw [h12]; exact length_pad_app ld1 hS.le)
    (by rw [h12, val_pad_app, ← cval_eq_val]; exact hb'),
    h1, h10, h11, h12, h13, val_pad_app, val_pad_app, ← cval_eq_val, ← cval_eq_val,
    ← cval_eq_val, ← cval_eq_val, List.nil_append, ← sc_eq]
  show Schnorr.sc P _ = Schnorr.sc P (DLHash.xval P m₀ m₁)
  congr 1
  exact ext_value' hv hb' hb (Ne.symm hbne)

/-- **`Spec` of `H_dl` with the explicit extraction machine**: every implementation with the
`H_dl` laws (exponent from `expSampler q t`) is well defined, and collision resistant with `λ`
bits when DL has `k` bits at `P` and `2^λ (1 + q/2^t) F ≤ 2^k`,
`F = DLHash.factor P λ (postM P)`. -/
theorem spec_of_laws (P : DLog.ZpParams) (secBits : ℕ) (impl : Impl CRHash.sig) (t N k : ℕ)
    (hv : P.Valid) (hlaws : DLHash.Laws P secBits impl (expSampler P.q t))
    (hcost : CRHash.cost impl ≤ N)
    (hpar : (2 : ℝ) ^ secBits * ((1 + (P.q : ℝ) / 2 ^ t) * DLHash.factor P secBits (postM P)) ≤
      2 ^ k) :
    Spec (CRHash (DLHash.params P secBits)) DLHash.dlRegistry
      (DLHash.submission P secBits impl N k) :=
  DLHash.spec_of_laws P secBits impl t N k hv hlaws (postM P) (postSpec hv) hcost hpar

end Foundations.DLHashM
