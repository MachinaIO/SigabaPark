import Definitions.Def_Foundations_GaloisIVDomains

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisLengths GaloisConcreteEncoding GaloisHashedIV GaloisPrefixBound GaloisBlockQueries
open Foundations.GaloisIVDomains

theorem solution {S : Type} (law : PMF S) (n B : ℕ) (left right : S → Fin n → NonceBytes)
    (valid : ∀ s i, (left s i).val.length≠12 ∧ (left s i).val≠[] ∧ left s i≠right s i ∧
      max (ivBlocks (left s i)) (ivBlocks (right s i))≤B) :
    prob (law.bind fun s => (uniformOfFintype R).map fun k =>
      decide (∃ i, tagPrefix 96 32 rfl (fieldIV k (left s i)) =
        tagPrefix 96 32 rfl (fieldIV k (right s i)))) (·=true) ≤
      (n:ℝ)*(((B+1:ℕ):ℝ)/2^96) := by
  exact GaloisIVDomains.adaptive law n B left right valid
