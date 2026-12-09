import Definitions.Def_Foundations_Impl_ConditionalKDF

open SigabaNeo Foundations

theorem solution (sec n m t e : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length = n) (side : PMF (List Bool)) (src : List Bool → List (PMF Y))
    (ht : ∀ i ∈ side.support, (src i).length ≤ t)
    (hm : ∀ i ∈ side.support, ∀ μ ∈ src i, ∀ y, (μ y).toReal ≤ 1/(2:ℝ)^e)
    (bits : t^2 * 2^(sec+m) ≤ 4 * 2^e) (A : Machine) :
    IndistBits sec A.cost ((ConditionalKDF.game sec n m hne hl side src false A) true).toReal
      ((ConditionalKDF.game sec n m hne hl side src true A) true).toReal ∧
    (let p := MatrixKDF.params sec n m Y hne
     let M := (LeftoverKDF.impl (MatrixKDF.evaluator sec n m Y hne hl)).machine KDF.Alg.eval
     t*M.time + M.descLen ≤ max 1 t * MatrixKDF.bound (KDF.paramsWord p).length n m) := by
  exact ⟨ConditionalKDF.secure sec n m t e Y hne hl side src ht hm bits A,
    ConditionalKDF.reuse_cost sec n m t Y hne hl⟩
