import Definitions.Def_Foundations_NonceStrideChallenger

namespace Foundations.NonceStrideNativeSecurity
open SigabaNeo Cslib NonceCounterWire NonceCounterSchedule.Game
open NonceStrideChallenger (machine budget game)
open NonceChallengeSecurity (erase)

theorem bound (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen)
    (hn : 2^v*L≤2^F.inLen) (ho : 0<F.outLen)
    (hm : ∀ x,Cipher.IsMsg p x → x.length≤L*F.outLen) (A : Machine 1) :
    let real := fun b => outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) b A)
    ∃ b, let C := machine p F v L b A
      C.cost≤budget p F v L A.time A.cost ∧ |real false-real true|≤
        2*|outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)| := by
  obtain ⟨b,h⟩ := advantage (params p v) F I L hn hm A
  refine ⟨b,NonceStrideChallenger.cost ..,?_⟩
  let P := params p v
  let M := NonceStrideCipher.impl p F v L I
  let C := machine p F v L b A
  have actual (d : Bool) : outputsOne (hybrid P F L hn (PRF.realFun F I) d A)=outputsOne (NonceCipher.ncpaExp P M d A) :=
    (erase _ (List.map (NonceDerivedCipher.nonce v))).symm.trans (congrArg outputsOne (NonceStrideGame.real p F v L I hf hk hn ho d A))
  have obs (law : PMF (List Bool → PMF (List Bool))) (hs : ∀ g∈law.support,PRFMAC.DetFun F.inLen F.outLen g) :
      outputsOne (PRF.prfExp F law C)=outputsOne (hybrid P F L hn law b A) :=
    (congrArg outputsOne (game p F v L hn ho b A law hs)).trans (erase _ (fun _ => ()))
  have real := obs (PRF.realFun F I) (PRFMAC.detFun_real F I hf (fun k x => ⟨_,CTRI.eval_eq_outF F I k x⟩))
  have ideal := obs (PRF.idealFun F) (PRFMAC.detFun_ideal F)
  dsimp only
  rw [←actual false,←actual true,real,ideal]
  rw [←NonceCounterSchedule.Game.experiment_eq P F L hn (PRF.realFun F I) b A,
    ←NonceCounterSchedule.Game.experiment_eq P F L hn (PRF.idealFun F) b A]
  exact h

theorem secure (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hw : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen) (hn : 2^v*L≤2^F.inLen)
    (ho : 0 < F.outLen) (hm : ∀ x,Cipher.IsMsg p x → x.length≤L*F.outLen) (hf : PRF.Secure F I)
    (level : 4*2^p.secBits*budget p F v L (2^p.secBits) (2^p.secBits)≤2^F.secBits) :
    NonceCipher.NCPASecure (params p v) (NonceStrideCipher.impl p F v L I) := by
  intro A
  let R := fun b => outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) b A)
  change (2:ℝ)^p.secBits*(R false-R true)^2≤A.cost
  by_cases ha : A.cost≤2^p.secBits
  · obtain ⟨b,hc,h⟩ := bound p F v L I hw hk hn ho hm A
    let C := machine p F v L b A
    let adv := outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)
    have ht := (show A.time≤A.cost from Nat.le_add_right ..).trans ha
    have mono : budget p F v L A.time A.cost≤budget p F v L (2^p.secBits) (2^p.secBits) :=
      Nat.mul_le_mul_left (NonceStrideChallenger.factor F.inLen v L F.outLen) (NonceChallengeUniform.mono _ _ _ _ ht ha)
    have hcle : 4*2^p.secBits*C.cost≤2^F.secBits :=
      (Nat.mul_le_mul_left _ (hc.trans mono)).trans level
    have he : (2:ℝ)^p.secBits*(2*|adv|)^2≤1 := by
      apply RandomNonceUniform.error_term F.secBits _ _ _ C.cost (by positivity) (by norm_num) (hf C)
      rw [show (2:ℝ)^p.secBits*2^2=4*2^p.secBits by ring]
      exact_mod_cast hcle
    have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hp
    exact ((mul_le_mul_of_nonneg_left hp (by positivity : 0≤(2:ℝ)^p.secBits)).trans he).trans (by exact_mod_cast A.one_le_cost)
  · have prob (b) : 0≤R b ∧ R b≤1 := by
      unfold R
      rw [MultiKeyChallenge.probability]
      exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((NonceCipher.ncpaExp _ _ b A).map Prod.fst) [true])⟩
    have h : |R false-R true|≤1 := abs_le.mpr ⟨by linarith [(prob false).1,(prob true).2],by linarith [(prob false).2,(prob true).1]⟩
    have d := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,one_pow] at d
    have big : (2:ℝ)^p.secBits≤A.cost := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge ha)
    exact (mul_le_mul_of_nonneg_left d (by positivity : 0≤(2:ℝ)^p.secBits)).trans (by simpa using big)

end Foundations.NonceStrideNativeSecurity
