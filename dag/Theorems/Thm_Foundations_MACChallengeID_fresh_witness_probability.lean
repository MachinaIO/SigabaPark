import Definitions.Def_Foundations_SigChallengeIDExtractedGame

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDExtractedGame

theorem Foundations.MACChallengeID.fresh_witness_probability
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let I := mac p q J n
    (ID.exp p I ID.Attack.weakActive A).toOuterMeasure {x | x.2.won=true} ≤
      success p I n ID.Attack.weakActive A + (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  sorry
