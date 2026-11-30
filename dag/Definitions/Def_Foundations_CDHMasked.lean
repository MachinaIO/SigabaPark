import Definitions.Def_Foundations_Game
import Mathlib.Algebra.Field.ZMod

/-! # CDH reductions for the two masked-product problems in §§21.11.5–6
We use additive group notation. The coordinate map specifies the DH relation
and public generator. Extraction uses only group operations, scalar action,
and arithmetic on known scalars. It never calls the inverse coordinate map.
-/
namespace Foundations.CDHMasked
open SigabaNeo
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)

def dh (x y : G) := e (e.symm x * e.symm y)

def extractOne (s t : G) (μ ν γ : ZMod q) (w : G) : G :=
  w + (γ*ν) • s + (γ*μ) • t - (γ^2*μ*ν) • e 1

def extractTwo (μ g h : ZMod q) (b v w₁ w₂ : G) : G :=
  (g-h)⁻¹ • (w₂-w₁) - μ • v + ((h+g)*μ) • b

theorem first_identity (s t : G) (μ ν γ : ZMod q) (w : G)
    (hw : w = dh e (s - γ • e μ) (t - γ • e ν)) :
    extractOne e s t μ ν γ w = dh e s t := by
  subst w
  apply e.symm.injective
  simp [extractOne,dh,smul_eq_mul]
  ring

theorem second_identity (u b v : G) (μ g h : ZMod q) (w₁ w₂ : G) (hne : g ≠ h)
    (h₁ : w₁ = dh e (u-g • e μ) (v-g • b))
    (h₂ : w₂ = dh e (u-h • e μ) (v-h • b)) :
    extractTwo μ g h b v w₁ w₂ = dh e u b := by
  subst w₁; subst w₂
  apply e.symm.injective
  simp [extractTwo,dh,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hne]
  ring

end Foundations.CDHMasked
