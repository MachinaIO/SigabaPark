import Definitions.Def_Foundations_SigChallengeIDExtractedGame

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDExtractedGame

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine ID.Attack.active.channels.length) :
    let I := signature p q J n
    (ID.exp p I ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      success p I n ID.Attack.active A + (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  intro I
  exact extraction p I n (fun v t => fresh _ _ _ _ _ _ _ _ v t) _ A
