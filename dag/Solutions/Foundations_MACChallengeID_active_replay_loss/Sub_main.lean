import Definitions.Def_Foundations_MACChallengeIDTrace

open Foundations SigabaNeo SigChallengeID MACChallengeIDTrace

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n N : ℕ)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let I := symmetric p q J n N
    (ID.exp p I ID.Attack.weakActive A).toOuterMeasure {x | x.2.won=true} ≤
      (experiment p I ID.Attack.weakActive A).toOuterMeasure {x | x.2.game.won=true ∧ x.2.replay=false} +
      (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  intro I
  exact win_split p I n (fun vk t => uniform_challenge _ _ _ _ _ _ _ _ vk t) ID.Attack.weakActive A
