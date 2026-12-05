import Definitions.Def_Foundations_MACChallengeIDTrace

open Foundations SigabaNeo SigChallengeID MACChallengeIDTrace

theorem Foundations.SigChallengeID.active_replay_loss
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n N : ℕ)
    (A : Machine ID.Attack.active.channels.length) :
    let I := asymmetric p q J n N
    (ID.exp p I ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      (experiment p I ID.Attack.active A).toOuterMeasure {x | x.2.game.won=true ∧ x.2.replay=false} +
      (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  sorry
