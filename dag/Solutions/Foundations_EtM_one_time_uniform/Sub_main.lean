import Definitions.Def_Foundations_EtM_SingleChallenge
import Definitions.Def_Foundations_EtM_FactorsP
import Definitions.Def_Foundations_NumberKit

open SigabaNeo Foundations

theorem solution :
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
        ∀ A : Machine 1, WinBits secBits A.cost ((EtM.OneTime.integrity (EtM.params secBits pE pM) impl A) true).toReal) := by
  obtain ⟨K,D,H⟩ := (EtMU.implB.add EtMU.cpa).add EtMU.ci
  refine ⟨K,D,fun s p q e m => ?_⟩
  let Z := s+(Cipher.paramsWord p).length+(MAC.paramsWord q).length+1
  have h : EtMP.costK s p q + EtMR.KCPA s p q + EtMR.KCI s p q ≤ K*Z^D := H ⟨s,p,q⟩
  have hi := @EtMP.isEtM s p q e m
  refine ⟨_,hi,EtMP.cost_le.trans (Nat.mul_le_mul_right _ (by omega : EtMP.costK s p q ≤ K*Z^D)),
    fun he hm hc => EtM.correct_of_isEtMImpl hi hc he hm,fun he hb => ?_,fun hm hc hb => ?_⟩
  · intro A hA
    let B := EtMR.machCPA s p q e m A
    have heq (t : Bool) := (EtM.cpaExp_eq hi A B (EtMR.cpaReductionLaw_machCPA s p q e m A) t)
    have ho (t : Bool) := EtM.OneTime.outputs_eq (EtM.OneTime.challenge s p q e m A hA t)
    unfold IndistBits
    rw [heq,heq,ho,ho]
    have hc : B.cost ≤ K*Z^D*(Cipher.cost e+MAC.cost m)^6*A.cost :=
      (EtMR.cost_machCPA_le s p q e m A).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    apply NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
      (Machine.one_le_cost A) _ hc (he B)
    · simpa using (show (2:ℝ)^s * (K*Z^D*(Cipher.cost e+MAC.cost m)^6 : ℕ) ≤ 2^p.secBits by exact_mod_cast hb)
    · simpa [B]
  · intro A
    let B := EtMR.machCI s p q e m A
    have hl := EtM.OneTime.integrity_le hi hc A B (EtMR.ciReductionLaw_machCI s p q e m A)
    have hB : B.cost ≤ K*Z^D*(Cipher.cost e+MAC.cost m)^6*A.cost :=
      (EtMR.cost_machCI_le s p q e m A).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    apply NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
      (Machine.one_le_cost A) _ hB (hm B)
    · simpa using (show (2:ℝ)^s * (K*Z^D*(Cipher.cost e+MAC.cost m)^6 : ℕ) ≤ 2^q.secBits by exact_mod_cast hb)
    · simpa using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hl
