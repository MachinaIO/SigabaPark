import Definitions.Def_Foundations_NonceIntegrityBits

namespace Foundations.NonceComposition
open SigabaNeo NonceSealTape NonceSealImpl

/-- Per-adversary costs in the two component security inequalities. -/
noncomputable def privacyCost (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1) :=
  NonceRouteReduction.loss (params s E M ad) A.time (I.machine NonceCipher.Alg.enc).time M J*A.cost

noncomputable def integrityCost (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1) :=
  NonceIntegrityReduction.costBound (params s E M ad) (J.machine NonceMAC.Alg.sign).time E I A

theorem costs (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad)
    (secE : NonceCipher.NCPASecure E I) (secM : NonceMAC.Secure M J) (A : Machine 1) :
    let p := params s E M ad
    let Z := impl p E I M J
    IndistBits E.secBits (privacyCost s E I M J ad A)
      (outputsOne (AEAD.cpaExp p Z false A)) (outputsOne (AEAD.cpaExp p Z true A)) ∧
    WinBits M.secBits (integrityCost s E I M J ad A) (prob (AEAD.ciExp p Z A) (·=true)) :=
  ⟨NonceRouteBits.privacy s E I M J ad A secE,NonceIntegrityBits.integrity s E I M J ad A hn dom secM⟩

theorem secure (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad)
    (secE : NonceCipher.NCPASecure E I) (secM : NonceMAC.Secure M J)
    (payE : ∀ A : Machine 1, A.cost<2^s → 2^s*privacyCost s E I M J ad A ≤ 2^E.secBits*A.cost)
    (payM : ∀ A : Machine 1, A.cost<2^s → 2^s*integrityCost s E I M J ad A ≤ 2^M.secBits*A.cost) :
    let p := params s E M ad
    let Z := impl p E I M J
    AEAD.CPASecure p Z ∧ AEAD.CISecure p Z := by
  let p := params s E M ad
  let Z := impl p E I M J
  constructor
  · intro A
    let a := outputsOne (AEAD.cpaExp p Z false A)
    let b := outputsOne (AEAD.cpaExp p Z true A)
    change (2:ℝ)^s*(a-b)^2≤A.cost
    by_cases h : A.cost<2^s
    · have hc : (2:ℝ)^E.secBits*(a-b)^2 ≤ privacyCost s E I M J ad A := (costs s E I M J ad hn dom secE secM A).1
      have hp : (2:ℝ)^s*privacyCost s E I M J ad A ≤ 2^E.secBits*A.cost := by exact_mod_cast payE A h
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2^E.secBits by positivity)).mp
      calc
        _ = (2:ℝ)^s*(2^E.secBits*(a-b)^2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hc (by positivity)).trans hp
    · have ha := PRPSwitch.outputsOne_mem (AEAD.cpaExp p Z false A)
      have hb := PRPSwitch.outputsOne_mem (AEAD.cpaExp p Z true A)
      change 0≤a ∧ a≤1 at ha
      change 0≤b ∧ b≤1 at hb
      have hs : (a-b)^2≤1 := by nlinarith [mul_nonneg (show 0≤1-(a-b) by linarith) (show 0≤1+(a-b) by linarith)]
      have hd : (2:ℝ)^s≤A.cost := by exact_mod_cast Nat.le_of_not_gt h
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by simpa using hd)
  · intro A
    let w := prob (AEAD.ciExp p Z A) (·=true)
    change (2:ℝ)^s*w≤A.cost
    by_cases h : A.cost<2^s
    · have hc : (2:ℝ)^M.secBits*w ≤ integrityCost s E I M J ad A := (costs s E I M J ad hn dom secE secM A).2
      have hp : (2:ℝ)^s*integrityCost s E I M J ad A ≤ 2^M.secBits*A.cost := by exact_mod_cast payM A h
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2^M.secBits by positivity)).mp
      calc
        _ = (2:ℝ)^s*(2^M.secBits*w) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hc (by positivity)).trans hp
    · have hw : w≤1 := by
        unfold w; rw [EtM.prob_true]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((AEAD.ciExp p Z A).coe_le_one true)
      have hd : (2:ℝ)^s≤A.cost := by exact_mod_cast Nat.le_of_not_gt h
      exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (by simpa using hd)

end Foundations.NonceComposition
