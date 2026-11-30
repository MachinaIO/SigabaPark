import Definitions.Def_Foundations_GaloisPolynomial

open SigabaNeo Foundations Foundations.GaloisBinary Foundations.GaloisPolynomial

theorem Foundations.GaloisMultiplyTape.modular_product (a b : W) (ha : a.length=128) (hb : b.length=128) :
    let M := GaloisMultiplyTape.machine 128
    M.run (encodeTuple [a,b]) = PMF.pure (product a b) ∧
      decode (product a b) = decode a * decode b ∧ (product a b).length=128 ∧
      M.cost ≤ GGMHM.KM*38000^2 := by
  sorry
