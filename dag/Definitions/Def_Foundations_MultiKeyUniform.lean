import Definitions.Def_Foundations_MultiKeyFixedGame

namespace Foundations.MultiKeyUniform
open SigabaNeo MultiKeyFixedIndex MultiKeyAdaptiveTape MultiKeyExchangeTape NonceSealTape

theorem local_mono (p : Cipher.Params) (e : ℕ) {t u : ℕ} (h : t≤u) :
    MultiKeyLocalTape.budget p t e ≤ MultiKeyLocalTape.budget p u e := by
  unfold MultiKeyLocalTape.budget MultiKeyQueryTape.bound
  dsimp only
  gcongr

theorem mono (p : Cipher.Params) (r e : ℕ) {t u : ℕ} (h : t≤u) :
    budget p t r e ≤ budget p u r e := by
  have hl := local_mono p e h
  have hs : scale p t r e≤scale p u r e := by unfold scale;omega
  have hw : width (scale p t r e) ≤ width (scale p u r e) := by unfold width;omega
  have hg : glueBudget (scale p t r e)≤glueBudget (scale p u r e) := by unfold glueBudget;gcongr
  have hf : Carry.onFirstFactor (width (scale p t r e))≤Carry.onFirstFactor (width (scale p u r e)) := by
    unfold Carry.onFirstFactor;omega
  have hp : postBudget p t (scale p t r e) e ≤ postBudget p u (scale p u r e) e := by
    dsimp only [postBudget];gcongr
  have hwork : work p t r e≤work p u r e := by dsimp only [work];gcongr
  have hws := InlineFwd.wsFactor_mono (Nat.mul_le_mul_left 2 h)
  unfold budget
  gcongr

theorem secure (p : Cipher.Params) (I : Impl Cipher.sig) (sec : ℕ)
    (hss : Cipher.SemanticallySecure p I)
    (hbudget : 2^sec*(2^sec)^2*budget p (2^sec) (I.machine Cipher.Alg.enc).time
      (I.machine Cipher.Alg.enc).cost ≤ 2^p.secBits) :
    ∀ A : Machine 1, IndistBits sec A.cost (outputsOne (MultiKeyFixedGame.multi p I A false))
      (outputsOne (MultiKeyFixedGame.multi p I A true)) := by
  intro A
  by_cases h : A.cost≤2^sec
  · have ht := (show A.time≤A.cost from Nat.le_add_right ..).trans h
    apply MultiKeyFixedGame.bits _ _ _ _ hss
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)) (mono _ _ _ ht)).trans hbudget
  · have hb (b : Bool) : 0≤outputsOne (MultiKeyFixedGame.multi p I A b) ∧ outputsOne (MultiKeyFixedGame.multi p I A b)≤1 := by
      rw [MultiKeyChallenge.probability]
      exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((MultiKeyFixedGame.multi p I A b).map Prod.fst) [true])⟩
    have hd : |outputsOne (MultiKeyFixedGame.multi p I A false)-outputsOne (MultiKeyFixedGame.multi p I A true)|≤1 :=
      abs_le.mpr ⟨by linarith [(hb false).1,(hb true).2],by linarith [(hb false).2,(hb true).1]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,one_pow] at hs
    have hc : (2:ℝ)^sec≤A.cost := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0≤(2:ℝ)^sec)).trans (by simpa using hc)

end Foundations.MultiKeyUniform
