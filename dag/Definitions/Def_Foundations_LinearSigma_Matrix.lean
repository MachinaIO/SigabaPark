import Definitions.Def_Foundations_LinearSigma_Arithmetic

/-! # Public systems of representation equations in Figure 19.8 -/
namespace Foundations.LinearSigma.Generic

variable {q m n : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

abbrev Statement (G : Type) (m n : ℕ) := (Fin m → Fin n → G) × (Fin m → G)

def matrixLinear (a : Fin m → Fin n → G) : Vec q n →ₗ[ZMod q] (Fin m → G) where
  toFun x i := ∑ j, x j • a i j
  map_add' x y := by funext i; simp [add_smul, Finset.sum_add_distrib]
  map_smul' s x := by funext i; simp [Finset.smul_sum, mul_smul]

def matrixModel (ex : Vec q n ↪ Word) (ev : (Fin m → G) ↪ Word)
    (ey : Statement G m n ↪ Word) (desc : Word) :
    Model q (Vec q n) (Fin m → G) (Statement G m n) where
  xword := ex
  vword := ev
  yword := ey
  desc := desc
  linear y := matrixLinear y.1
  target y := y.2

theorem matrix_relation (ex : Vec q n ↪ Word) (ev : (Fin m → G) ↪ Word)
    (ey : Statement G m n ↪ Word) (desc : Word) (x) (y) :
    (matrixModel ex ev ey desc).rel.rel x y ↔ ∀ i, ∑ j, x j • y.1 i j = y.2 i :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

end Foundations.LinearSigma.Generic
