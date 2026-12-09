import Definitions.Def_Foundations_SigChallengeIDSigningHistory

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDSigningHistory

theorem Foundations.SigChallengeID.logged_forgery_bound
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (A : Machine ID.Attack.active.channels.length) :
    let I := signature p q J n
    (ID.exp p I ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      terminal p I n ID.Attack.active A (fun vk s => ∃ c z, s.1.2=some (c,z) ∧
        Signature.verify q J vk c z=PMF.pure [true] ∧ Signature.Wins q (some (c,z),s.2,[true])) +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  sorry
