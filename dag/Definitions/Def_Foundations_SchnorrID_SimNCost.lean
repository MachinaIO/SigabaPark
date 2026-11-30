import Definitions.Def_Foundations_SchnorrID_SimNLay
import SigabaNeoStd.Machines.Compose.LinCost

/-!
# Schnorr identification: the cost of the closed simulator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The cost of `SimN.simN A ℓ Tc full` with the clock `Tsim A ℓ Tc w` is at most
`costK · cost A · (w + ℓ + 1) ^ costE` whenever `Tc ≤ A.time` (`cost_simN_le`).

* states (`card_NS`): `29 + 2 h + A.states · (2 ℓ + 578)`, `h` the number of digits of the
  preparation's counter; the states of the preparation are not multiplied by `A.states`, and the
  core's `digit_core_aux` bounds `3 ^ kA · (s + h) · (kA + 1 + size s + h)` by `60 · cost A`;
* description length (`descLen_simN_le`): `≤ 262440 · (2ℓ + 607) · (29 + size (2ℓ + 607)) · cost A`;
* clock: `Tsim ≤ 136 · cost A · (w + ℓ + 1)` (`dprepTime_le`).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing

/-- The constant of the cost bound. -/
def costK : ℕ := 262440 * 607 * 636 + 136

/-- The degree of the cost bound. -/
def costE : ℕ := 2

theorem card_NS (A : Machine 3) (ℓ Tc : ℕ) :
    Nat.card (NS A ℓ Tc) =
      29 + 2 * (Inline.clockDigits A.tapes Tc).length + A.states * (2 * ℓ + 578) := by
  rw [Nat.card_eq_fintype_card]
  simp only [NS, Ctx, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Compose.DigitPrep.card_DState, Fintype.card_fin, Fintype.card_bool, Fintype.card_option,
    Inline.LStep.card]
  ring

theorem descLen_simN_le (A : Machine 3) (ℓ Tc : ℕ) (full : Bool) (T : ℕ) (hT : Tc ≤ A.time) :
    (Machine.ofPTM (simN A ℓ Tc full) T).descLen ≤
      262440 * (2 * ℓ + 607) * (29 + Nat.size (2 * ℓ + 607)) * A.cost := by
  have hcore := SigabaNeo.digit_core_aux A.tapes A.states Tc
    (Inline.clockDigits A.tapes Tc).length A.cost A.one_le_states'
    (by unfold Machine.cost; omega)
    (A.descLen_ge.trans (by unfold Machine.cost; omega))
    (SigabaNeo.clockDigits_length_le_size _ _) (SigabaNeo.clockDigits_mul_le _ _)
    (SigabaNeo.clockDigits_length_digits _ _)
  have hs := A.one_le_states'
  have hst : (Machine.ofPTM (simN A ℓ Tc full) T).states = Nat.card (NS A ℓ Tc) := rfl
  have htp : (Machine.ofPTM (simN A ℓ Tc full) T).tapes = A.tapes + 6 := rfl
  rw [Machine.descLen, hst, htp, card_NS]
  clear hst htp
  generalize (Inline.clockDigits A.tapes Tc).length = h at *
  generalize A.cost = X at *
  generalize A.states = s at *
  generalize A.tapes = k at *
  set K := 2 * ℓ + 607 with hK
  set C := 29 + Nat.size K with hC
  set u := k + 1 + Nat.size s + h with hu
  set S := 29 + 2 * h + s * (2 * ℓ + 578) with hSdef
  have hS : S ≤ (s + h) * K := by
    rw [hSdef, hK]; nlinarith
  have hsize : Nat.size S ≤ Nat.size s + h + 1 + Nat.size K := by
    have e1 := Nat.size_le_size hS
    have e2 := SigabaNeo.size_mul_le' (s + h) K
    have e3 := SigabaNeo.size_add_le' s h
    have e4 := SigabaNeo.size_le_self' h
    omega
  have hE : Machine.entryBits (k + 6) S 0 ≤ C * u := by
    unfold Machine.entryBits
    have hu1 : 1 ≤ u := by omega
    have h0 : Nat.size 0 = 0 := Nat.size_zero
    have e : C * u = 29 * u + Nat.size K * u := by rw [hC]; ring
    have e2 : Nat.size K ≤ Nat.size K * u := Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc 6 * S * 3 ^ (k + 6) * 3 ^ 0 * Machine.entryBits (k + 6) S 0
      ≤ 6 * ((s + h) * K) * 3 ^ (k + 6) * 3 ^ 0 * (C * u) := by gcongr
    _ = 4374 * K * C * (3 ^ k * (s + h) * u) := by rw [pow_add]; ring
    _ ≤ 4374 * K * C * (60 * X) := by gcongr
    _ = 262440 * K * C * X := by ring

theorem Tsim_le (A : Machine 3) (ℓ Tc w : ℕ) (hT : Tc ≤ A.time) :
    Tsim A ℓ Tc w ≤ 136 * A.cost * (w + ℓ + 1) := by
  have h1 := Compose.DigitPrep.dprepTime_le A.tapes Tc
  have h2 := SigabaNeo.clockDigits_length_le_size A.tapes Tc
  have h3 := SigabaNeo.size_le_self' Tc
  have hc := A.one_le_cost
  have htc : A.time ≤ A.cost := by unfold Machine.cost; omega
  have e : 136 * A.cost * (w + ℓ + 1) = 136 * A.cost * w + 136 * A.cost * ℓ + 136 * A.cost := by
    ring
  have ew : w ≤ A.cost * w := Nat.le_mul_of_pos_left _ (by omega)
  have el : ℓ ≤ A.cost * ℓ := Nat.le_mul_of_pos_left _ (by omega)
  unfold Tsim initT
  nlinarith

/-- **The cost of the closed simulator.** -/
theorem cost_simN_le (A : Machine 3) (ℓ Tc w : ℕ) (full : Bool) (hT : Tc ≤ A.time) :
    (Machine.ofPTM (simN A ℓ Tc full) (Tsim A ℓ Tc w)).cost ≤
      costK * A.cost * (w + ℓ + 1) ^ costE := by
  have hd := descLen_simN_le A ℓ Tc full (Tsim A ℓ Tc w) hT
  have ht := Tsim_le A ℓ Tc w hT
  have hK : 2 * ℓ + 607 ≤ 607 * (w + ℓ + 1) := by nlinarith
  have hC : 29 + Nat.size (2 * ℓ + 607) ≤ 636 * (w + ℓ + 1) := by
    have := SigabaNeo.size_le_self' (2 * ℓ + 607); nlinarith
  have hX : 1 ≤ w + ℓ + 1 := by omega
  have hd' : (Machine.ofPTM (simN A ℓ Tc full) (Tsim A ℓ Tc w)).descLen ≤
      262440 * 607 * 636 * A.cost * (w + ℓ + 1) ^ 2 := by
    calc _ ≤ 262440 * (2 * ℓ + 607) * (29 + Nat.size (2 * ℓ + 607)) * A.cost := hd
      _ ≤ 262440 * (607 * (w + ℓ + 1)) * (636 * (w + ℓ + 1)) * A.cost := by gcongr
      _ = _ := by ring
  have ht' : 136 * A.cost * (w + ℓ + 1) ≤ 136 * A.cost * (w + ℓ + 1) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX)
  have hti : (Machine.ofPTM (simN A ℓ Tc full) (Tsim A ℓ Tc w)).time = Tsim A ℓ Tc w := rfl
  rw [Machine.cost, hti, costK, costE]
  nlinarith

end SimN
end SchnorrID
end Foundations
