import Definitions.Def_Foundations_SigChallengeIDSigningHistory

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDSigningHistory

theorem Foundations.MACChallengeID.logged_forgery_bound
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n∈q.msgLens)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let I := mac p q J n
    (ID.exp p I ID.Attack.weakActive A).toOuterMeasure {x | x.2.won=true} ≤
      terminal p I n ID.Attack.weakActive A (fun k s => ∃ c z, s.1.2=some (c,z) ∧
        MAC.forgeryWins q J k s.2 (encodeTuple [c,z])=PMF.pure true) +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  sorry
