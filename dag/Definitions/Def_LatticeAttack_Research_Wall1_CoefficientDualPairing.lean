import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientCongruenceLattice
import Definitions.Def_LatticeAttack_Research_Wall1_DualFiberLattice

set_option autoImplicit true

/-! Exact modular annihilator of the explicitly encoded coefficient lattice. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientCongruenceLattice
open Finset
open scoped Classical

/-- Pairing with an encoded primal vector factors through its selected coordinates modulo q. -/
theorem encoded_pairing_mod {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) (w : Fin h → ℤ) (p : Coordinates a) :
    (∑ i, (w i : ZMod 3329) * (encode a L p i : ZMod 3329)) =
      ∑ j, (∑ i, (w i : ZMod 3329) * (L i j : ZMod 3329)) * (p.1 j : ZMod 3329) := by
  have hq : (3329 : ZMod 3329) = 0 := by decide +kernel
  have he (i : Fin h) : (encode a L p i : ZMod 3329) =
      ∑ j, (L i j : ZMod 3329) * (p.1 j : ZMod 3329) := by
    unfold encode
    split_ifs <;> push_cast <;> simp [hq]
  simp_rw [he, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [sum_mul]

/-- The modular dual equations are equivalent to q-divisibility of every
integer pairing with the entire encoded primal lattice. -/
theorem dual_iff_encoded_pairing_dvd {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) (w : Fin h → ℤ) :
    (∀ j, ∑ i, (w i : ZMod 3329) * (L i j : ZMod 3329) = 0) ↔
      ∀ p : Coordinates a, (3329 : ℤ) ∣ ∑ i, w i * encode a L p i := by
  constructor
  · intro hw p
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3329).mp
    push_cast
    rw [encoded_pairing_mod]
    simp [hw]
  · intro hw j
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3329).mpr
      (hw (Pi.single j 1, 0))
    push_cast at hz
    rw [encoded_pairing_mod] at hz
    simpa [Pi.single_apply, mul_ite] using hz

/-- The same integer dual used by the theta bounds annihilates the coefficient lattice. -/
theorem integerDual_iff_encoded_pairing_dvd
    (p : SlackMomentCertificate.CoefficientEncoding 7 4) (w : Fin 7 → ℤ) :
    w ∈ DualMinorDivisibility.integerDual p ↔
      ∀ z : Coordinates p.1, (3329 : ℤ) ∣ ∑ i, w i * encode p.1 (lift p.2) z i := by
  have h := dual_iff_encoded_pairing_dvd p.1 (lift p.2) w
  change (∀ j, ∑ i, (w i : ZMod 3329) * p.2 i j = 0) ↔ _
  simpa only [lift, Int.cast_natCast, ZMod.natCast_zmod_val] using h

end SigabaNeo.Wall1.CoefficientCongruenceLattice
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.dual_iff_encoded_pairing_dvd

#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.integerDual_iff_encoded_pairing_dvd
