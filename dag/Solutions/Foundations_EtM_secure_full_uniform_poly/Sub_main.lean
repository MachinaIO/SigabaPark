import Definitions.Def_Foundations_EtM_FactorsP

open SigabaNeo Foundations

theorem solution :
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
  obtain ⟨K,D,H⟩ := (EtMU.implB.add EtMU.cpa).add EtMU.ci
  refine ⟨K,D,fun s p q e m => ?_⟩
  let Z := s+(Cipher.paramsWord p).length+(MAC.paramsWord q).length+1
  have h : EtMP.costK s p q + EtMR.KCPA s p q + EtMR.KCI s p q ≤ K*Z^D := H ⟨s,p,q⟩
  have hi := @EtMP.isEtM s p q e m
  refine ⟨_,hi,EtMP.cost_le.trans (Nat.mul_le_mul_right _ (by omega : EtMP.costK s p q ≤ K*Z^D)),
    fun he hm hc => EtM.correct_of_isEtMImpl hi hc he hm,fun he hb => ?_,fun hm hc hb => ?_⟩
  · apply EtM.cpaSecure_of_reduction hi he _ hb
    intro A
    refine ⟨_,EtMR.cpaReductionLaw_machCPA s p q e m A,?_⟩
    have hh := (EtMR.cost_machCPA_le s p q e m A).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : EtMR.KCPA s p q ≤ K*Z^D)))
    simpa [mul_assoc] using hh
  · apply EtM.ciSecure_of_reduction hi hc hm _ hb
    intro A
    refine ⟨_,EtMR.ciReductionLaw_machCI s p q e m A,?_⟩
    have hh := (EtMR.cost_machCI_le s p q e m A).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : EtMR.KCI s p q ≤ K*Z^D)))
    simpa [mul_assoc] using hh
