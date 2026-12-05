import Definitions.Def_Foundations_Impl_RSAHashFactorKey

open SigabaNeo Foundations Foundations.RSATDF.MachCommon Foundations.RSAHashFactorKey

theorem solution (rp : RSA.Params) (bs : Finset ℕ) :
    (machine rp bs).cost ≤ budget rp.primeBits (dWidth rp) := by
  exact cost rp bs
