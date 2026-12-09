import Definitions.Def_Foundations_Impl_MatrixKDF

open SigabaNeo Foundations MatrixKDF

theorem Foundations.MatrixKDF.spec_uniform (R : Registry) (sec n m : ℕ)
    (Y : Finset (List Bool)) (hne : Y.Nonempty) (hlen : ∀ y ∈ Y, y.length = n)
    (hb : 2^(sec+m) ≤ 4 * Y.card) :
    Spec (KDF (params sec n m Y hne)) R (submission sec n m Y hne hlen R) := by
  sorry
