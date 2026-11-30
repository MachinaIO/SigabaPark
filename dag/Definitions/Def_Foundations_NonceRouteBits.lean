import Definitions.Def_Foundations_NonceRouteReduction
import Definitions.Def_Foundations_Impl_PRPSwitch

namespace Foundations.NonceRouteBits
open SigabaNeo Cslib NonceSealTape NonceSealImpl NonceRouteReduction

theorem privacy (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1)
    (secure : NonceCipher.NCPASecure E I) :
    let p := params s E M ad
    let Z := impl p E I M J
    let R := (I.machine NonceCipher.Alg.enc).time
    IndistBits E.secBits (loss p A.time R M J * A.cost)
      (outputsOne (AEAD.cpaExp p Z false A)) (outputsOne (AEAD.cpaExp p Z true A)) := by
  intro p Z R
  let B := loss p A.time R M J * A.cost
  let f (b : Bool) (km : W) : PMF W := if km.length=M.keyLen then
    (NonceCipher.ncpaExp E I b (adversary p R M J km A)).map Prod.fst else PMF.pure []
  have mix (b : Bool) : outputsOne (AEAD.cpaExp p Z b A) =
      (((uniformWord M.keyLen).bind (f b)) [true]).toReal := by
    rw [GGM.outputsOne_eq,averaged,PMF.map_bind]
    congr 2
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro km hk
    simp [f,BitString.length_of_mem_support_uniformList hk,p,R]
  have pos : (0:ℝ) < 2^E.secBits := by positivity
  have h (k : W) : |(f false k [true]).toReal - (f true k [true]).toReal| ≤ Real.sqrt (B / (2:ℝ)^E.secBits) := by
    by_cases hk : k.length=M.keyLen
    · simp only [f,hk,ite_true]
      have hh := secure (adversary p R M J k A)
      unfold IndistBits at hh
      rw [GGM.outputsOne_eq,GGM.outputsOne_eq] at hh
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ pos).mpr
      rw [mul_comm]
      exact hh.trans (by exact_mod_cast cost p R M J k A hk)
    · simp [f,hk] <;> positivity
  have hh := PRPSwitch.abs_bind_sub_le (uniformWord M.keyLen) (f false) (f true) [true]
    (Real.sqrt (B / (2:ℝ)^E.secBits)) (Real.sqrt_nonneg _) h
  unfold IndistBits
  rw [mix,mix]
  have hh₂ := mul_self_le_mul_self (abs_nonneg _) hh
  rw [← sq,← sq,sq_abs] at hh₂
  rw [Real.sq_sqrt (by positivity)] at hh₂
  simpa only [mul_comm (2^E.secBits : ℝ)] using (le_div_iff₀ pos).mp hh₂

end Foundations.NonceRouteBits
