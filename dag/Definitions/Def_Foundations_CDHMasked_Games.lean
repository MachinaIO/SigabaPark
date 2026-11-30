import Definitions.Def_Foundations_CDHMasked
import Definitions.Def_Foundations_Impl_HashSign
import CslibFrontier.Probability.PMF.Uniform

/-! # Success-preserving reductions for the two masked CDH games
The public group elements are independent uniform scalar multiples of the
generator. All reductions invoke the masked-product solver exactly once.
-/
namespace Foundations.CDHMasked
open Cslib SigabaNeo
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)

abbrev One (q : ℕ) (G : Type) := G → G → G → G → PMF (ZMod q × G)
abbrev Two (q : ℕ) (G : Type) := G → G → G → PMF (ZMod q × ZMod q × G × G × G)

noncomputable def uniformS (q : ℕ) [Fact q.Prime] := Probability.PMF.uniformOfFintype (ZMod q)

noncomputable def first (A : One q G) (s t : G) : PMF G :=
  (uniformS q).bind fun μ => (uniformS q).bind fun ν =>
    (A (e μ) (e ν) s t).map fun z => extractOne e s t μ ν z.1 z.2

noncomputable def second (A : Two q G) (s t : G) : PMF G :=
  (uniformS q).bind fun μ => (A (e μ) t s).map fun (g,h,v,w₁,w₂) => extractTwo μ g h t v w₁ w₂

noncomputable def cdh (B : G → G → PMF G) : PMF Bool := by
  classical
  exact (uniformS q).bind fun s => (uniformS q).bind fun t =>
    (B (e s) (e t)).map fun w => decide (w = dh e (e s) (e t))

noncomputable def oneGame (A : One q G) : PMF Bool := by
  classical
  exact (uniformS q).bind fun s => (uniformS q).bind fun t =>
    (uniformS q).bind fun μ => (uniformS q).bind fun ν =>
      (A (e μ) (e ν) (e s) (e t)).map fun (γ,w) =>
        decide (w = dh e (e s - γ • e μ) (e t - γ • e ν))

noncomputable def twoGame (A : Two q G) : PMF Bool := by
  classical
  exact (uniformS q).bind fun s => (uniformS q).bind fun t =>
    (uniformS q).bind fun μ => (A (e μ) (e t) (e s)).map fun (g,h,v,u,w) =>
      decide (g ≠ h ∧ u = dh e (e s - g • e μ) (v - g • e t) ∧
        w = dh e (e s - h • e μ) (v - h • e t))

private theorem bind_mono {X : Type} (μ : PMF X) (f g : X → PMF Bool)
    (h : ∀ x, f x true ≤ g x true) : μ.bind f true ≤ μ.bind g true := by
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)

private theorem map_mono {X : Type} (μ : PMF X) (f g : X → Bool) (h : ∀ x, f x = true → g x = true) :
    μ.map f true ≤ μ.map g true := by
  classical
  simp only [PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases a : f x = true
  · simp [a,h x a]
  · simp [a]

theorem one_bound (A : One q G) : oneGame e A true ≤ cdh e (first e A) true := by
  classical
  unfold oneGame cdh first
  simp only [PMF.map_bind,PMF.map_comp]
  iterate 4 (apply bind_mono; intro)
  apply map_mono
  rintro ⟨γ,w⟩ hw
  exact decide_eq_true (first_identity e _ _ _ _ γ w (of_decide_eq_true hw))

theorem two_bound (A : Two q G) : twoGame e A true ≤ cdh e (second e A) true := by
  classical
  unfold twoGame cdh second
  simp only [PMF.map_bind,PMF.map_comp]
  iterate 3 (apply bind_mono; intro)
  apply map_mono
  rintro ⟨g,h,v,u,w⟩ hw
  obtain ⟨hne,h₁,h₂⟩ := of_decide_eq_true hw
  exact decide_eq_true (second_identity e _ _ v _ g h u w hne h₁ h₂)

end Foundations.CDHMasked
