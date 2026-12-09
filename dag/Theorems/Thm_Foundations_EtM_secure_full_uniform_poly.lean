import Definitions.Def_Foundations_Impl_EtM

open SigabaNeo Foundations

/-- All coefficients are fixed before the public parameters. The security budget grows exponentially in the base levels and the overhead polynomially in the encoded lengths. -/
theorem Foundations.EtM.secure_full_uniform_poly :
    ∃ K D : ℕ, ∀ (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)
    (e : Impl Cipher.sig) (mac : Impl MAC.sig),
    ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ (K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 16 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (CPACipher.CPASecure pE e →
        2 ^ secBits * ((K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pE.secBits →
        AE.CPASecure (EtM.params secBits pE pM) impl) ∧
      (MAC.Secure pM mac → EtM.CtIsMsg pE pM e →
        2 ^ secBits * ((K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pM.secBits →
        AE.CISecure (EtM.params secBits pE pM) impl) := by
  sorry
