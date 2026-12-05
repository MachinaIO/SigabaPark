import Definitions.Def_Foundations_HashSign_SCost2
import Definitions.Def_Foundations_SchnorrIDC_SimCostKit

/-!
# Hash-and-sign (Theorem 13.1): the cost of `B_S` and the statement of the theorem node

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). Continuation of
`Def_Foundations_HashSign_SCost2`, with `Y = cost s + cost hI + cost A`:

* `outer_factor`: the factor of the outer inliner of `B_S` is at most `factK 5 1 cO · Y^20`
  (`factor_gen`, `HfS_bounds`, and `3^m = 3^45 · 9^(H.tapes + P.tapes) ≤ 3^45 · Y^4`);
* `clk_factor`: the factor of the clock is at most `factK 2 3 cI · Y^20`;
* **`cost_machBS_le`**: `cost B_S ≤ KS · Y^43`;
* **`sReduction_exists_polyE_proof`**: the statement of `Foundations.HashSign.sReduction_exists_polyE`
  (Boneh–Shoup Theorem 13.1, the signature adversary `B_S`) with `K = KS · 2^43`, `d = e = 43`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Cost3

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig) (A : Machine 1)

theorem le_Y4 {u c Y : ℕ} (h : u ≤ c * Y) (hY : 1 ≤ Y) : u ≤ c * Y ^ 4 :=
  h.trans (Nat.mul_le_mul_left _ (by calc Y = Y ^ 1 := (pow_one Y).symm
    _ ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)))

theorem le2_Y4 {u c Y : ℕ} (h : u ≤ c * Y ^ 2) (hY : 1 ≤ Y) : u ≤ c * Y ^ 4 :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (by norm_num)))

/-- **The factor of the outer inliner.** -/
theorem outer_factor :
    InlineFwd.fwdFactor0 (HfS (spr secBits pS pH s hI A)) (QS (spr secBits pS pH s hI A))
        (spr secBits pS pH s hI A).La 2 * InlineFwd.wsFactor 2 ≤
      factK 5 1 (cO secBits pS pH) * Yc s hI A ^ 20 := by
  set sp := spr secBits pS pH s hI A with hsp
  set Y := Yc s hI A with hYdef
  have hY : 1 ≤ Y := one_le_Yc s hI A
  have hb := HfS_bounds secBits pS pH s hI A
  obtain ⟨-, -, hh, hp, -⟩ := basics s hI A
  apply factor_gen (HfS sp) (QS sp) sp.La 2 (cO secBits pS pH) Y hY
  · have : ∑ o, Fintype.card (HfS sp o).State ≤ ∑ _o : Fin 5, cC secBits pS pH * Y ^ 2 :=
      Finset.sum_le_sum fun o _ => (hb o).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    refine le2_Y4 (this.trans ?_) hY
    unfold cO; nlinarith
  · have : QS sp ≤ ∑ _o : Fin 5, cT secBits pS pH * Y ^ 2 :=
      Finset.sum_le_sum fun o _ => (hb o).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    refine le2_Y4 (this.trans ?_) hY
    unfold cO; nlinarith
  · refine le_Y4 ((La_le secBits pS pH s hI A).trans ?_) hY
    exact Nat.mul_le_mul_right _ (by unfold cO cLa; omega)
  · unfold cO; omega
  · have e : 42 + mTapes sp.Mc = 45 + 2 * ((hI.machine CRHash.Alg.hash).tapes +
        (hI.machine CRHash.Alg.setup).tapes) := by
      simp only [mTapes, SPar.Mc, padM, hsp, spr]; ring
    rw [e, pow_add, pow_mul, pow_add]
    have h1 : 3 ^ (hI.machine CRHash.Alg.hash).tapes ≤ Y := (pow_tapes_le _).trans hh
    have h2 : 3 ^ (hI.machine CRHash.Alg.setup).tapes ≤ Y := (pow_tapes_le _).trans hp
    have h3 : (3 ^ 2) ^ (hI.machine CRHash.Alg.hash).tapes *
        (3 ^ 2) ^ (hI.machine CRHash.Alg.setup).tapes ≤ Y ^ 4 := by
      rw [← pow_mul, ← pow_mul, mul_comm 2 (hI.machine CRHash.Alg.hash).tapes,
        mul_comm 2 (hI.machine CRHash.Alg.setup).tapes, pow_mul, pow_mul]
      calc (3 ^ (hI.machine CRHash.Alg.hash).tapes) ^ 2 *
            (3 ^ (hI.machine CRHash.Alg.setup).tapes) ^ 2 ≤ Y ^ 2 * Y ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)
        _ = Y ^ 4 := by ring
    calc 3 ^ 45 * ((3 ^ 2) ^ (hI.machine CRHash.Alg.hash).tapes *
          (3 ^ 2) ^ (hI.machine CRHash.Alg.setup).tapes) ≤ 3 ^ 45 * Y ^ 4 :=
        Nat.mul_le_mul_left _ h3
      _ ≤ cO secBits pS pH * Y ^ 4 := Nat.mul_le_mul_right _ (by unfold cO; omega)

/-- **The factor of the clock.** -/
theorem clk_factor :
    clkFactor (spr secBits pS pH s hI A).L (spr secBits pS pH s hI A).La ≤
      factK 2 3 (cI secBits pS pH) * Yc s hI A ^ 20 := by
  set sp := spr secBits pS pH s hI A with hsp
  set Y := Yc s hI A with hYdef
  have hY : 1 ≤ Y := one_le_Yc s hI A
  have hN : sp.N ≤ cN secBits pS pH * Y := N_le secBits pS pH s hI A
  have hL : sp.L ≤ sp.N := L_le_N secBits pS pH s hI A
  have hLa : sp.La ≤ cLa secBits pS pH * Y := La_le secBits pS pH s hI A
  set L := sp.L
  set La := sp.La
  have hLY : L ≤ cN secBits pS pH * Y := hL.trans hN
  have pfA := pcount_fA (L + 1) (L + 1) La (L + 1)
  have pfC := pcount_fC false
  have sfA := size_le_pcount _ (lf_fA (L + 1) (L + 1) La (L + 1))
  have sfC := size_le_pcount _ (lf_fC false)
  have sn := size_le_pcount _ lf_nop2
  rw [pcount_nop42] at sn
  unfold clkFactor
  apply factor_gen (clkR L La) (Qc L La) La 0 (cI secBits pS pH) Y hY
  · have hc : ∀ o, Fintype.card (clkR L La o).State ≤ cI1 secBits pS pH * Y := by
      intro o
      have := card_fR (padM 0) o.castSucc L (L + 1) (L + 1) La (L + 1) (Bc L La) false
      refine (show Fintype.card (clkR L La o).State ≤ _ from this).trans ?_
      unfold cI1
      rw [show (482 * cN secBits pS pH + 60 * cLa secBits pS pH + 7780) * Y =
        482 * (cN secBits pS pH * Y) + 60 * (cLa secBits pS pH * Y) + 7780 * Y by ring]
      omega
    have : ∑ o, Fintype.card (clkR L La o).State ≤ ∑ _o : Fin 2, cI1 secBits pS pH * Y :=
      Finset.sum_le_sum fun o _ => hc o
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    refine le_Y4 (this.trans ?_) hY
    unfold cI; nlinarith
  · have hB : Bc L La ≤ b1 secBits pS pH * Y := by
      unfold Bc b1
      rw [show (2 * cN secBits pS pH + 4 + cLa secBits pS pH) * Y =
        2 * (cN secBits pS pH * Y) + 4 * Y + cLa secBits pS pH * Y by ring]
      omega
    have hpa : pcount (fA (L + 1) (L + 1) La (L + 1)) ≤ a1 secBits pS pH * Y := by
      unfold a1
      rw [show (8 * cN secBits pS pH + 78 + cLa secBits pS pH) * Y =
        8 * (cN secBits pS pH * Y) + 78 * Y + cLa secBits pS pH * Y by ring]
      omega
    have t1 := tb_le _ (lf_fA (L + 1) (L + 1) La (L + 1)) (Bc L La)
    have t2 := tb_le _ (lf_fC false) (Bc L La)
    have t3 := tb_le _ lf_nop2 (Bc L La)
    rw [pcount_nop42] at t3
    have q1 : pcount (fA (L + 1) (L + 1) La (L + 1)) *
        (2 * (Bc L La + pcount (fA (L + 1) (L + 1) La (L + 1))) + 5) ≤
        a1 secBits pS pH * (2 * (b1 secBits pS pH + a1 secBits pS pH) + 5) * Y ^ 2 := by
      calc _ ≤ (a1 secBits pS pH * Y) * ((2 * (b1 secBits pS pH + a1 secBits pS pH) + 5) * Y) :=
            Nat.mul_le_mul hpa (by nlinarith)
        _ = _ := by ring
    have q2 : pcount (fC false) * (2 * (Bc L La + pcount (fC false)) + 5) ≤
        50 * (2 * (b1 secBits pS pH + 50) + 5) * Y ^ 2 := by
      calc _ ≤ 50 * ((2 * (b1 secBits pS pH + 50) + 5) * Y) := Nat.mul_le_mul pfC (by nlinarith)
        _ ≤ _ := by nlinarith
    have q3 : 1 * (2 * (Bc L La + 1) + 5) ≤ (2 * (b1 secBits pS pH + 1) + 5) * Y ^ 2 := by
      nlinarith
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have hQ : Qc L La ≤ cI2 secBits pS pH * Y ^ 2 := by
      unfold Qc fTime takeTime queryTime cI2
      have e : (3 * cN secBits pS pH + 11 + a1 secBits pS pH * (2 * (b1 secBits pS pH +
          a1 secBits pS pH) + 5) + (4 * cN secBits pS pH + 16 + 3 * cLa secBits pS pH) +
          50 * (2 * (b1 secBits pS pH + 50) + 5) + (2 * (b1 secBits pS pH + 1) + 5) + 1) * Y ^ 2 =
          3 * (cN secBits pS pH * Y ^ 2) + 11 * Y ^ 2 + a1 secBits pS pH *
            (2 * (b1 secBits pS pH + a1 secBits pS pH) + 5) * Y ^ 2 +
          (4 * (cN secBits pS pH * Y ^ 2) + 16 * Y ^ 2 + 3 * (cLa secBits pS pH * Y ^ 2)) +
          50 * (2 * (b1 secBits pS pH + 50) + 5) * Y ^ 2 +
          (2 * (b1 secBits pS pH + 1) + 5) * Y ^ 2 + Y ^ 2 := by ring
      rw [e]
      have := mul_Y_le hLY hY
      have := mul_Y_le hLa hY
      have : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
      omega
    refine le2_Y4 (hQ.trans ?_) hY
    unfold cI; nlinarith
  · refine le_Y4 (hLa.trans ?_) hY
    unfold cI; nlinarith
  · exact Nat.zero_le _
  · have e : 42 + mTapes (padM 0) = 45 := rfl
    rw [e]
    calc 3 ^ 45 ≤ cI secBits pS pH := by unfold cI; omega
      _ ≤ cI secBits pS pH * Y ^ 4 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hY)

/-- **The cost of `B_S`**: at most `KS · Y^43`. -/
theorem cost_machBS_le :
    (machBS secBits pS pH s hI A).cost ≤ KS secBits pS pH * Yc s hI A ^ 43 := by
  set sp := spr secBits pS pH s hI A with hsp
  set Y := Yc s hI A with hYdef
  have hY : 1 ≤ Y := one_le_Yc s hI A
  have h1 := InlineFwd.cost_fwdMachine_le (HfS sp) (A5 secBits pS pH s hI A) (encS ([], []))
    (QS sp) sp.La
  have hws : (encS ([], [])).length = 2 := rfl
  rw [hws] at h1
  have hO := outer_factor secBits pS pH s hI A
  have h2 := InSubmit.cost_submit_le (OutQ.outQuery (clk (Fetch.fetch A) sp.L sp.La) sp.La)
    (Nx pS s)
  have h3 := OutQ.cost_outQuery_le (clk (Fetch.fetch A) sp.L sp.La) sp.La
  have h4 := cost_clk_le (Fetch.fetch A) sp.L sp.La
  have hC := clk_factor secBits pS pH s hI A
  have h5 := Fetch.cost_fetch_le A
  have hNx : InSubmit.subFactor (Nx pS s) ≤ (2 * cNx secBits pS pH + 39) * Y := by
    have : Nx pS s ≤ cNx secBits pS pH * Y := Nx_le secBits pS pH s hI A
    unfold InSubmit.subFactor
    rw [show (2 * cNx secBits pS pH + 39) * Y = 2 * (cNx secBits pS pH * Y) + 39 * Y by ring]
    omega
  have hLa : sp.La + 29 ≤ (cLa secBits pS pH + 29) * Y := by
    have : sp.La ≤ cLa secBits pS pH * Y := La_le secBits pS pH s hI A
    rw [show (cLa secBits pS pH + 29) * Y = cLa secBits pS pH * Y + 29 * Y by ring]
    omega
  have ha : A.cost ≤ Y := by unfold Yc at hYdef; omega
  have hA5 : (A5 secBits pS pH s hI A).cost ≤
      ((2 * cNx secBits pS pH + 39) * Y) * (((cLa secBits pS pH + 29) * Y) *
        ((factK 2 3 (cI secBits pS pH) * Y ^ 20) * (111 * Y))) := by
    unfold A5
    refine h2.trans (Nat.mul_le_mul hNx (h3.trans (Nat.mul_le_mul hLa (h4.trans
      (Nat.mul_le_mul hC (h5.trans (Nat.mul_le_mul_left _ ha)))))))
  calc (machBS secBits pS pH s hI A).cost
      ≤ (InlineFwd.fwdFactor0 (HfS sp) (QS sp) sp.La 2 * InlineFwd.wsFactor 2) *
          (A5 secBits pS pH s hI A).cost := h1
    _ ≤ (factK 5 1 (cO secBits pS pH) * Y ^ 20) *
          (((2 * cNx secBits pS pH + 39) * Y) * (((cLa secBits pS pH + 29) * Y) *
            ((factK 2 3 (cI secBits pS pH) * Y ^ 20) * (111 * Y)))) := Nat.mul_le_mul hO hA5
    _ = KS secBits pS pH * Y ^ 43 := by unfold KS; ring

/-- **The statement of `Foundations.HashSign.sReduction_exists_polyE`** (Boneh–Shoup,
Theorem 13.1, the signature adversary `B_S`). -/
theorem sReduction_exists_polyE_proof (secBits : ℕ) (pS : Signature.Params)
    (pH : CRHash.Params) :
    ∃ K d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1),
      ∃ B : Machine 1, HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
  refine ⟨KS secBits pS pH * 2 ^ 43, 43, 43, fun s hI A => ⟨machBS secBits pS pH s hI A,
    sReductionLaw_machBS secBits pS pH s hI A, ?_⟩⟩
  have hc := cost_machBS_le secBits pS pH s hI A
  have hX : 1 ≤ Signature.cost s + CRHash.cost hI := by
    have := (s.machine Signature.Alg.keyGen).one_le_cost
    unfold Signature.cost; unfold Machine.cost at this; omega
  have ha := A.one_le_cost
  have hYle : Yc s hI A ≤ 2 * (Signature.cost s + CRHash.cost hI) * A.cost := by
    unfold Yc; nlinarith
  calc (machBS secBits pS pH s hI A).cost ≤ KS secBits pS pH * Yc s hI A ^ 43 := hc
    _ ≤ KS secBits pS pH * (2 * (Signature.cost s + CRHash.cost hI) * A.cost) ^ 43 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hYle 43)
    _ = KS secBits pS pH * 2 ^ 43 * (Signature.cost s + CRHash.cost hI) ^ 43 * A.cost ^ 43 := by
        ring

end Cost3

end Foundations.HashSignS
