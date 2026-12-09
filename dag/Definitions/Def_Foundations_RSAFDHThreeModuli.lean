import Definitions.Def_Foundations_RSAFDHIntervalKeys
import Definitions.Def_Foundations_SigmaCoinDenominator

/-! # An RSA key distribution with three equally likely public moduli
Any key generator using a bounded number of fair bits can be padded to a
fixed-length tape. Counting the tapes giving modulus 391 rules out equality
with the ideal key distribution already at five-bit primes and exponent three. -/
namespace Foundations.RSAFDHThreeModuli
open SigabaNeo Cslib Probability.PMF
def params : RSA.Params := ⟨5,3⟩
def moduli : Finset ℕ := {391,493,667}
def product (pq : ℕ × ℕ) := pq.1*pq.2
theorem keys : (RSA.primePairs 5 3).Nonempty := ⟨(17,23),by decide⟩
noncomputable def ideal := (RSA.modLaw params keys).map product
theorem third (m : ℕ) (hm : m∈moduli) :
    (ideal.toOuterMeasure {m}).toReal=1/3 := by
  change (((uniformOfFinset (RSA.primePairs 5 3) keys).map product).toOuterMeasure {m}).toReal=_
  rw [PMF.toOuterMeasure_map_apply]
  let : DecidablePred (· ∈ product ⁻¹' ({m} : Set ℕ)) := fun x => inferInstanceAs (Decidable (product x=m))
  rw [toOuterMeasure_uniformOfFinset_toReal]
  have pairs : (RSA.primePairs 5 3).card=6 := by decide
  have two : ((RSA.primePairs 5 3).filter (· ∈ product ⁻¹' {m})).card=2 := by
    simp [moduli] at hm
    rcases hm with rfl|rfl|rfl <;> decide
  rw [two,pairs]
  norm_num
theorem impossible (T : ℕ) (read : BitString T → ℕ) :
    (uniformOfFintype (BitString T)).map read ≠ ideal := by
  classical
  intro eq
  have measure := third 391 (by decide)
  rw [←eq,PMF.toOuterMeasure_map_apply,toOuterMeasure_uniformOfFintype_toReal] at measure
  let k := (Finset.univ.filter (· ∈ read ⁻¹' ({391} : Set ℕ))).card
  have card : Fintype.card (BitString T)=2^T := by simp [BitString]
  rw [card] at measure
  change (k:ℝ)/(2^T:ℕ) = 1/3 at measure
  have h : k*3=2^T := by
    have h₁ := (div_eq_div_iff (by positivity) (by norm_num)).mp measure
    simp only [one_mul] at h₁
    exact_mod_cast h₁
  have dvd : 3 ∣ 2^T := ⟨k,by simpa [Nat.mul_comm] using h.symm⟩
  exact (by decide : ¬(3∣2:Prop)) (Nat.prime_three.dvd_of_dvd_pow dvd)
theorem bounded (M : Machine) (x : List Bool) (read : List Bool → ℕ) :
    (∀ m ∈ moduli, (ideal.toOuterMeasure {m}).toReal=1/3) ∧
      (M.run x).map read ≠ ideal := by
  refine ⟨third,?_⟩
  obtain ⟨f,h⟩ := SigmaCoinDenominator.law M x
  rw [h,BitString.uniformList,PMF.map_comp,PMF.map_comp]
  exact impossible _ _
end Foundations.RSAFDHThreeModuli
