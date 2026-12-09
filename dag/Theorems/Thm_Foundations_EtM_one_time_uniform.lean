import Definitions.Def_Foundations_EtM_SingleChallenge
import Definitions.Def_Foundations_EtM_FactorsP
import Definitions.Def_Foundations_NumberKit

open SigabaNeo Foundations

theorem Foundations.EtM.one_time_uniform :
    ∃ K D : ℕ, ∀ (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)
    (e : Impl Cipher.sig) (mac : Impl MAC.sig),
    ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
      AE.cost impl ≤ (K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 16 ∧
      (Cipher.Correct pE e → MAC.Correct pM mac → EtM.CtIsMsg pE pM e →
        AE.Correct (EtM.params secBits pE pM) impl) ∧
      (Cipher.SemanticallySecure pE e →
        2 ^ secBits * ((K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pE.secBits →
        ∀ A : Machine 1, EtM.OneTime.OneQuery A (Cipher.paramsWord (EtM.params secBits pE pM)) →
          IndistBits secBits A.cost
            (outputsOne (CPACipher.cpaExp (EtM.params secBits pE pM) (AE.enc (EtM.params secBits pE pM) impl) false A))
            (outputsOne (CPACipher.cpaExp (EtM.params secBits pE pM) (AE.enc (EtM.params secBits pE pM) impl) true A))) ∧
      ((∀ B : Machine 1, WinBits pM.secBits B.cost ((EtM.OneTime.forge pM mac B) true).toReal) → EtM.CtIsMsg pE pM e →
        2 ^ secBits * ((K*(secBits+(Cipher.paramsWord pE).length+(MAC.paramsWord pM).length+1)^D) * (Cipher.cost e + MAC.cost mac) ^ 6) ≤
          2 ^ pM.secBits →
        ∀ A : Machine 1, WinBits secBits A.cost ((EtM.OneTime.integrity (EtM.params secBits pE pM) impl A) true).toReal) := by sorry
