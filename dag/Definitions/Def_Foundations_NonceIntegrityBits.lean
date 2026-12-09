import Definitions.Def_Foundations_NonceIntegrityReduction
import Definitions.Def_Foundations_NonceRouteBits
import Definitions.Def_Foundations_GaloisMaskGame

namespace Foundations.NonceIntegrityBits
open SigabaNeo Cslib NonceSealTape NonceSealImpl NonceIntegrityReduction

theorem integrity (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad) (secure : NonceMAC.Secure M J) :
    let p := params s E M ad
    WinBits M.secBits (costBound p (J.machine NonceMAC.Alg.sign).time E I A)
      (prob (AEAD.ciExp p (impl p E I M J) A) (·=true)) := by
  intro p
  let R := (J.machine NonceMAC.Alg.sign).time
  let B := costBound p R E I A
  let f (ke : W) : PMF Bool := if ke.length=E.keyLen then
    NonceMAC.forgeExp M J (adversary p R E I ke A) else PMF.pure false
  have mx : prob (AEAD.ciExp p (impl p E I M J) A) (·=true) ≤
      (((uniformWord E.keyLen).bind f) true).toReal := by
    apply (averaged s E I M J ad A hn dom).trans_eq
    rw [EtM.prob_true]
    congr 2
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro ke hk
    simp [f,BitString.length_of_mem_support_uniformList hk,p,R]
  have pos : (0:ℝ) < 2^M.secBits := by positivity
  have hb : prob ((uniformWord E.keyLen).bind f) (·=true) ≤ B / (2:ℝ)^M.secBits := by
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro k
    by_cases hk : k.length=E.keyLen
    · rw [show f k = NonceMAC.forgeExp M J (adversary p R E I k A) from if_pos hk]
      have hh := secure (adversary p R E I k A)
      apply (le_div_iff₀ pos).mpr
      rw [mul_comm]
      exact hh.trans (Nat.cast_le.mpr (cost p R E I k A hk))
    · rw [show f k = PMF.pure false from if_neg hk,EtM.prob_true]
      simp [PMF.pure_apply] <;> positivity
  rw [EtM.prob_true] at hb
  unfold WinBits
  rw [mul_comm]
  exact (le_div_iff₀ pos).mp (mx.trans hb)

end Foundations.NonceIntegrityBits
