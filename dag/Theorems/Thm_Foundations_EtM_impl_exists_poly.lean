import Definitions.Def_Foundations_Impl_EtM

open SigabaNeo Foundations

theorem Foundations.EtM.impl_exists_poly (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧ AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ d := by
  sorry
