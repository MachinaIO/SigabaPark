import Definitions.Def_Foundations_SubsetSumSearch
import Definitions.Def_Foundations_SubsetSumDyadic

namespace Foundations.SubsetSumFiniteSearch
open SigabaNeo Cslib Cslib.Probability.PMF Foundations.SubsetSumProjection Foundations.SubsetSumDecoder Foundations.SubsetSumDyadic Foundations.SubsetSumUnits Foundations.SubsetSumSearch
open scoped BigOperators

theorem reduce {n q : ℕ} [NeZero q] (hq : SmallUnits n q)
    (enc : Instance n q → List Bool) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k t : ℕ) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    ∃ D : BitString A.time → Instance n q → Bool,
      (∀ v, observe (uniformOfFintype (BitString A.time)) D v =
        (A.run (enc v)).map (fun w => decide (w=[true]))) ∧
      (|A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc)|/(2*(n+1))-δ)/8 - bias n q t ≤
        𝔼 a : Weights n q, (experiment (draw n q t (uniformOfFintype (BitString A.time))) D k a true).toReal := by
  intro real ideal
  obtain ⟨D,hD⟩ := replay A enc
  let ρ := uniformOfFintype (BitString A.time)
  have ee : gap ρ D = A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc) := by
    have h := mass A enc real (observe ρ D) hD
    rw [show real=(uniformOfFintype (BitString n)).bind (planted (q := q)) from rfl,PMF.bind_bind,
      toReal_uniformOfFintype_bind_apply] at h
    unfold gap
    rw [h,mass A enc ideal (observe ρ D) hD]
  exact ⟨D,hD,ee ▸ inversion_dyadic hq ρ D δ hδ k t hk hsize⟩

end Foundations.SubsetSumFiniteSearch
