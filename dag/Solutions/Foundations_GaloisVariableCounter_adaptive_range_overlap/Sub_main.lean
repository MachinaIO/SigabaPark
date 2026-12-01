import Definitions.Def_Foundations_GaloisVariableCounter

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisBlockQueries GaloisCounter GaloisPolynomial GaloisPrefixBound GaloisConcreteField GaloisHashedIV GaloisIVDomains
open Foundations.GaloisVariableCounter

theorem solution {S : Type} (law : PMF S) (n B : ℕ) (left right : S → Fin n → NonceBytes)
    (m₁ m₂ : S → Fin n → ℕ)
    (valid : ∀ s i, (left s i).val.length≠12 ∧ (left s i).val≠[] ∧ left s i≠right s i ∧
      max (ivBlocks (left s i)) (ivBlocks (right s i))≤B) :
    (law.bind fun s => (uniformOfFintype R).map fun k => (s,k)).toOuterMeasure
      {z | ∃ i, ranges (initial z.2 (left z.1 i)) (initial z.2 (right z.1 i)) (m₁ z.1 i) (m₂ z.1 i)} ≤
      ENNReal.ofReal ((n:ℝ)*(((B+1:ℕ):ℝ)/2^96)) := by
  exact GaloisVariableCounter.adaptive_overlap law n B left right m₁ m₂ valid
