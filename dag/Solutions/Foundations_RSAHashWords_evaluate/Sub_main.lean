import Definitions.Def_Foundations_Impl_RSAHashWords

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.RSAHashWords

theorem solution (L B sec e n y : ℕ) (l b : List Bool) (hL : l.length=L) (hB : b.length=B)
    (hmin : 2^(L+1) ≤ n) (hn : n < 2^(L+3)) (hy : y<n) :
    (machine L B sec e).run (input L B sec n y l b) =
      PMF.pure (encodeTuple [toBits (L+3) (base l ^ e * y^val b % n)]) := by
  exact run_hash L B sec e n y l b hL hB hmin hn hy
