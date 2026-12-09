import Definitions.Def_Foundations_SigChallengeIDReduction

open Foundations
open SigabaNeo Cslib SigChallengeIDReductionCost
open SigChallengeIDReduction

theorem Foundations.MACChallengeID.weak_active_identification : ∃ K D : ℕ, ∀ (x : Mac), x.n∈x.q.msgLens → MAC.Correct x.q x.J →
    MAC.SecureWithVerification x.q x.J →
    ID.Correct x.p (SigChallengeIDActiveCalls.mac x.p x.q x.J x.n) ∧
    prob (ID.exp x.p (SigChallengeIDActiveCalls.mac x.p x.q x.J x.n) MACChallengeIDSessionJournal.atk x.A)
      (fun r => r.2.won=true) ≤ ((K*(x.size+1)^D : ℕ) : ℝ)/2^x.q.secBits+(x.A.time.choose 2 : ℝ)/2^x.n := by
  sorry
