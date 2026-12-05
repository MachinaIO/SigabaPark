import Definitions.Def_Foundations_MACChallengeIDNativeSecurity
import Definitions.Def_Foundations_SigChallengeIDNativeSecurity
import Definitions.Def_Foundations_SigChallengeIDReductionCost
import Definitions.Def_Foundations_SigChallengeIDNativeCorrect

/-! # Concrete security of MAC and signature challenge-response identification -/
namespace Foundations.SigChallengeIDReduction
open SigabaNeo Cslib SigChallengeIDReductionCost

private theorem transfer {α β : Type} (X : PMF α) (E : α → Prop) (Y : PMF β) (F : β → Prop)
    (t n bits c k : ℕ)
    (h : X.toOuterMeasure {a | E a} ≤ Y.toOuterMeasure {b | F b} + (t : ℕ)*((1 : ENNReal)/2^n))
    (secure : WinBits bits c (prob Y F)) (cost : c≤k) :
    prob X E ≤ (k : ℝ)/2^bits+(t : ℝ)/2^n := by
  have fin := Probability.PMF.toOuterMeasure_ne_top Y {b | F b}
  have replay : (t : ENNReal)*((1 : ENNReal)/2^n)≠⊤ := by finiteness
  have law := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,replay⟩) h
  rw [ENNReal.toReal_add fin replay] at law
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,mul_one_div] at law
  have key : prob Y F≤(k : ℝ)/2^bits := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact secure.trans (by exact_mod_cast cost)
  exact law.trans (add_le_add key le_rfl)

theorem mac_security : ∃ K D : ℕ, ∀ (x : Mac), x.n∈x.q.msgLens → MAC.Correct x.q x.J →
    MAC.SecureWithVerification x.q x.J →
    ID.Correct x.p (SigChallengeIDActiveCalls.mac x.p x.q x.J x.n) ∧
    prob (ID.exp x.p (SigChallengeIDActiveCalls.mac x.p x.q x.J x.n) MACChallengeIDSessionJournal.atk x.A)
      (fun r => r.2.won=true) ≤ ((K*(x.size+1)^D : ℕ) : ℝ)/2^x.q.secBits+(x.A.time.choose 2 : ℝ)/2^x.n := by
  obtain ⟨K,D,cost⟩ := SigChallengeIDReductionCost.mac
  refine ⟨K,D,?_⟩
  intro x hn hc hs
  exact ⟨SigChallengeIDNativeCorrect.mac _ _ _ _ hn hc,
    transfer _ _ _ _ _ _ _ _ _ (MACChallengeIDNativeSecurity.security _ _ _ hc _ hn x.A)
      (hs _) (cost x)⟩

theorem signature_security : ∃ K D : ℕ, ∀ (x : Sig), x.n∈x.q.msgLens → Signature.Correct x.q x.J →
    Signature.Secure x.q x.J →
    ID.Correct x.p (SigChallengeIDActiveCalls.signature x.p x.q x.J x.n) ∧
    prob (ID.exp x.p (SigChallengeIDActiveCalls.signature x.p x.q x.J x.n) ID.Attack.active x.A)
      (fun r => r.2.won=true) ≤ ((K*(x.size+1)^D : ℕ) : ℝ)/2^x.q.secBits+(x.A.time.choose 2 : ℝ)/2^x.n := by
  obtain ⟨K,D,cost⟩ := SigChallengeIDReductionCost.signature
  refine ⟨K,D,?_⟩
  intro x hn hc hs
  exact ⟨SigChallengeIDNativeCorrect.signature _ _ _ _ hn hc,
    transfer _ _ _ _ _ _ _ _ _ (SigChallengeIDNativeSecurity.security _ _ _ _ hn x.A)
      (hs _) (cost x)⟩

end Foundations.SigChallengeIDReduction
