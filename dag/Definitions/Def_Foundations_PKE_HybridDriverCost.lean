import Definitions.Def_Foundations_PKE_HybridLocalEnc
import Definitions.Def_Foundations_HashSign_SCost3

/-!
# Uniform polynomial cost of the hybrid's public-key bootstrap

The simulated adversary's clock bounds requests and the scheme's cost bounds replies.
The input submission and simulation clock therefore have a factor polynomial in
these two independent sizes. This estimate uses the state count and clock of the
fixed forwarding routine directly.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM ElGamalM.ElG EtMM EtMR SchnorrIDR NumberKit HashSignS

def clockC : ℕ := 3 ^ 45 + 1000000

theorem clock_factor (L La Y : ℕ) (hY : 1 ≤ Y) (hL : L ≤ Y) (hLa : La ≤ Y) :
    clkFactor L La ≤ factK 2 3 clockC * Y ^ 20 := by
  have pfA := pcount_fA (L + 1) (L + 1) La (L + 1)
  have pfC := pcount_fC false
  have sfA := size_le_pcount _ (lf_fA (L + 1) (L + 1) La (L + 1))
  have sfC := size_le_pcount _ (lf_fC false)
  have sn := size_le_pcount _ lf_nop2
  rw [pcount_nop42] at sn
  unfold clkFactor
  apply factor_gen (clkR L La) (HashSignS.Qc L La) La 0 clockC Y hY
  · have hc : ∀ o, Fintype.card (clkR L La o).State ≤ 8322 * Y := by
      intro o
      have hh := card_fR (padM 0) o.castSucc L (L + 1) (L + 1) La (L + 1) (Bc L La) false
      exact (show Fintype.card (clkR L La o).State ≤ _ from hh).trans (by omega)
    have hz := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hc o)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hz
    apply le_Y4 (hz.trans ?_) hY
    unfold clockC; omega
  · have hB : Bc L La ≤ 7 * Y := by unfold Bc; omega
    have hp : pcount (fA (L + 1) (L + 1) La (L + 1)) ≤ 87 * Y := by omega
    have t1 := tb_le _ (lf_fA (L + 1) (L + 1) La (L + 1)) (Bc L La)
    have t2 := tb_le _ (lf_fC false) (Bc L La)
    have t3 := tb_le _ lf_nop2 (Bc L La)
    rw [pcount_nop42] at t3
    have q1 := Nat.mul_le_mul hp (show 2 * (Bc L La + pcount (fA (L + 1) (L + 1) La (L + 1))) + 5
      ≤ 193 * Y by omega)
    have q2 := Nat.mul_le_mul pfC (show 2 * (Bc L La + pcount (fC false)) + 5 ≤ 119 * Y by omega)
    have q3 : 2 * (Bc L La + 1) + 5 ≤ 21 * Y := by omega
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have ht : HashSignS.Qc L La ≤ 30000 * Y ^ 2 := by
      unfold HashSignS.Qc fTime takeTime queryTime
      rw [show 87 * Y * (193 * Y) = 16791 * Y ^ 2 by ring] at q1
      omega
    apply le2_Y4 (ht.trans ?_) hY
    exact Nat.mul_le_mul_right _ (by unfold clockC; omega)
  · apply le_Y4 (hLa.trans ?_) hY
    exact Nat.le_mul_of_pos_left _ (by unfold clockC; omega)
  · exact Nat.zero_le _
  · change 3 ^ 45 ≤ clockC * Y ^ 4
    exact (show 3 ^ 45 ≤ clockC by unfold clockC; omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hY))

def schemeSize (p : Params) (impl : Impl sig) :=
  p.secBits + (encFinset p.msgLens).length + cost impl + 1

theorem driver_factor (p : Params) (impl : Impl sig) (A : Machine 2) :
    InSubmit.subFactor (viewCap p impl) * clkFactor A.time (cost impl + 1) ≤
      (59 * factK 2 3 clockC) * schemeSize p impl ^ 21 * A.cost ^ 20 := by
  let Z := schemeSize p impl
  have hZ : 1 ≤ Z := by unfold Z schemeSize; omega
  have hA := A.one_le_cost
  have hY : 1 ≤ Z * A.cost := by simpa using Nat.mul_le_mul hZ hA
  have hT : A.time ≤ Z * A.cost := by
    have ht : A.time ≤ A.cost := by unfold Machine.cost; omega
    exact ht.trans (Nat.le_mul_of_pos_left _ hZ)
  have hL : cost impl + 1 ≤ Z * A.cost :=
    (show cost impl + 1 ≤ Z by unfold Z schemeSize; omega).trans (Nat.le_mul_of_pos_right _ hA)
  have hK : (impl.machine Alg.keyGen).time ≤ cost impl := by unfold cost; omega
  have hN : InSubmit.subFactor (viewCap p impl) ≤ 59 * Z := by
    simp [InSubmit.subFactor, viewCap, paramsWord, ElGamalR.length_encodeTuple, unary, Z, schemeSize]
    omega
  refine (Nat.mul_le_mul hN (clock_factor _ _ _ hY hT hL)).trans_eq ?_
  change 59 * Z * (factK 2 3 clockC * (Z * A.cost) ^ 20) =
    59 * factK 2 3 clockC * Z ^ 21 * A.cost ^ 20
  rw [mul_pow]
  ring

/-- The remaining part of the wrapper factor depends only on the four handler
routines and the fixed initial state. -/
noncomputable def handlerFactor {p : Params} {impl : Impl sig} {A : Machine 2} {j : ℕ}
    (R : Routines p impl A j) : ℕ :=
  let l := (stateWord j ([], [])).length
  InlineFwd.fwdFactor0 R.H R.Q (cost impl + 1) l * InlineFwd.wsFactor l

theorem machine_cost_of_handlerFactor {p : Params} {impl : Impl sig} {A : Machine 2}
    {j K d e : ℕ} (R : Routines p impl A j)
    (h : handlerFactor R ≤ K * schemeSize p impl ^ d * A.cost ^ e) :
    (machine R).cost ≤ K * (59 * factK 2 3 clockC) *
      schemeSize p impl ^ (d + 21) * A.cost ^ (e + 21) := by
  have hb := Nat.mul_le_mul_right A.cost (Nat.mul_le_mul h (driver_factor p impl A))
  have hr := machine_cost R
  change (machine R).cost ≤ handlerFactor R * InSubmit.subFactor (viewCap p impl) *
    clkFactor A.time (cost impl + 1) * A.cost at hr
  rw [Nat.mul_assoc (handlerFactor R)] at hr
  refine hr.trans (hb.trans_eq ?_)
  rw [pow_add, pow_add]
  ring

/-- Raw resource quantities for the missing per-call implementations. The finite
transition table charges an exponential in the number of scratch tapes. -/
noncomputable def resources {p : Params} {impl : Impl sig} {A : Machine 2} {j : ℕ}
    (R : Routines p impl A j) : ℕ :=
  (∑ o, Fintype.card (R.H o).State) + R.Q + 3 ^ R.scratch +
    (stateWord j ([], [])).length + cost impl + 1

theorem handlerFactor_le {p : Params} {impl : Impl sig} {A : Machine 2} {j : ℕ}
    (R : Routines p impl A j) :
    handlerFactor R ≤ factK 4 2 1 * resources R ^ 5 := by
  let c := resources R
  have hpos := Nat.one_le_pow R.scratch 3 (by decide)
  have hc : 1 ≤ c := by unfold c resources; omega
  have hh := factor_gen R.H R.Q (cost impl + 1) (stateWord j ([], [])).length c 1 le_rfl
    (by simp only [c, resources, one_pow, mul_one]; omega) (by simp only [c, resources, one_pow, mul_one]; omega)
    (by simp only [c, resources, one_pow, mul_one]; omega) (by unfold c resources; omega)
    (by simp only [c, resources, one_pow, mul_one]; omega)
  change handlerFactor R ≤ factK 4 2 1 * c ^ 5
  refine (show handlerFactor R ≤ factK 4 2 c by simpa [handlerFactor] using hh).trans ?_
  have h1 := Nat.pow_le_pow_right hc (show 1 ≤ 5 by decide)
  have h2 := Nat.pow_le_pow_right hc (show 2 ≤ 5 by decide)
  have h3 := Nat.pow_le_pow_right hc (show 3 ≤ 5 by decide)
  have h4 := Nat.pow_le_pow_right hc (show 4 ≤ 5 by decide)
  have h0 := Nat.one_le_pow 5 c hc
  simp only [pow_one] at h1
  have hchan : InlineFwd.chanFactor 2 = 99 := by decide
  unfold factK
  rw [hchan]
  ring_nf
  omega

theorem cost_of_resources {p : Params} {impl : Impl sig} {A : Machine 2} {j K d e : ℕ}
    (R : Routines p impl A j) (h : resources R ≤ K * schemeSize p impl ^ d * A.cost ^ e) :
    (machine R).cost ≤ (factK 4 2 1 * K ^ 5) * (59 * factK 2 3 clockC) *
      schemeSize p impl ^ (d * 5 + 21) * A.cost ^ (e * 5 + 21) := by
  apply machine_cost_of_handlerFactor R
  refine (handlerFactor_le R).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5)).trans_eq ?_)
  simp only [mul_pow, pow_mul]
  ring

end Foundations.PKE.HybridRelay
