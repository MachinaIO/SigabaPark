import Definitions.Def_Foundations_EtM_Machines

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧ AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ d :=
  EtMM.impl_exists_poly secBits pE pM
