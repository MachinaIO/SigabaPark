import Definitions.Def_Foundations_Impl_EtM

open SigabaNeo Foundations

theorem Foundations.EtM.secure_full_poly (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K R d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ d ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ d) ≤ 2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * (R * (Cipher.cost e + MAC.cost mac) ^ d) ≤ 2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  sorry
