import Definitions.Def_Foundations_Impl_MatrixKDF

open SigabaNeo Foundations MatrixKDF

theorem solution (R : Registry) (sec n m : ℕ)
    (Y : Finset (List Bool)) (hne : Y.Nonempty) (hlen : ∀ y ∈ Y, y.length = n)
    (hb : 2^(sec+m) ≤ 4 * Y.card) :
    Spec (KDF (params sec n m Y hne)) R (submission sec n m Y hne hlen R) := by
  let E := evaluator sec n m Y hne hlen
  constructor
  · intro (i : Fin 2) _
    change (if i = 0 then KDF.WellDefined _ (LeftoverKDF.impl E)
      else KDF.SecureKDF _ (LeftoverKDF.impl E))
    split
    · exact LeftoverKDF.wellDefined E
    · exact LeftoverKDF.secure E (universal sec n m Y hne hlen) hb
  · exact (LeftoverKDF.cost_eq E).le.trans (cost_le sec n m Y hne hlen)
