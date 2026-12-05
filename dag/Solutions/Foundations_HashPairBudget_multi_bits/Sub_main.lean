import Definitions.Def_Foundations_HashPairBudget
import Definitions.Def_Foundations_ElGamal_Machines

open Foundations Foundations.HashPairBudget SigabaNeo

theorem solution (p : UHF.Params) (I : Impl UHF.sig) (outBits : ℕ)
    (h : UHF.ComputationalUHF p I) (hbits : 2 ^ (2 * outBits) * budget p ≤ 2 ^ p.secBits) :
    ∀ A : Machine, WinBits outBits A.cost (prob (UHF.muhfExp p I A) (· = true)) := by
  classical
  intro A
  unfold WinBits
  by_cases cheap : A.cost < 2 ^ outBits
  · have ht : A.time ≤ A.cost := Nat.le_add_right _ _
    have hQ : ∀ w ∈ (A.run (UHF.paramsWord p)).support, ∀ ms, UHF.decodeList w = some ms →
        ms.Nodup → (∀ m ∈ ms, UHF.IsMsg p.msgLens m) → ms.length ≤ A.time := by
      intro w hw ms hd _ _
      have enc : encodeTuple ms = w := by
        unfold UHF.decodeList at hd
        split at hd
        next h =>
          cases Option.some.inj hd
          exact Classical.choose_spec h
        next => contradiction
      have len : ms.length ≤ (encodeTuple ms).length := by
        rw [Glue.length_encodeTuple]
        clear hd enc
        induction ms with
        | nil => simp
        | cons m ms ih => simp_all; omega
      exact (enc ▸ len).trans (ElGamalM.length_le_time_of_mem A _ _ hw)
    have hwin := adv_le p I h A _ hQ
    have hchoose : A.time.choose 2 ≤ A.cost * 2 ^ outBits := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul ht (by omega))
    have hc : (A.time.choose 2 : ℝ) ≤ (A.cost : ℝ) * 2 ^ outBits := by exact_mod_cast hchoose
    have hb : (2 : ℝ)^outBits * 2^outBits * budget p ≤ (2 : ℝ)^p.secBits := by
      rw [← pow_add]
      simpa [two_mul] using (show (2 : ℝ)^(2*outBits) * budget p ≤ 2^p.secBits by exact_mod_cast hbits)
    calc
      _ ≤ (2:ℝ)^outBits * ((A.time.choose 2 : ℝ) * (budget p / (2:ℝ)^p.secBits)) := by gcongr
      _ ≤ (2:ℝ)^outBits * (((A.cost:ℝ) * 2^outBits) * (budget p / (2:ℝ)^p.secBits)) := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        calc
          _ = (A.cost:ℝ) * ((2:ℝ)^outBits * 2^outBits * budget p) := by ring
          _ ≤ _ := by gcongr
  · have hc : (2:ℝ)^outBits ≤ A.cost := by exact_mod_cast le_of_not_gt cheap
    exact (mul_le_of_le_one_right (by positivity) (CarterWegman.prob_le_one _)).trans hc
