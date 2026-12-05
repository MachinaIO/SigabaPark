import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID

theorem Foundations.SigChallengeID.fresh_challenge_bound
    {H : Type} (hist : PMF H) (past : H → Finset Word) (vk commit : H → Word)
    (p : ID.Params) (n N Q : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (hQ : ∀ h ∈ hist.support, (past h).card ≤ Q) :
    let I := implementation p n N pw G S V hv
    (hist.bind (fun h => (ID.verify1 p I (vk h) (commit h)).map
      (fun r => decide (r.1 ∈ past h)))).toOuterMeasure {true} ≤
      Q * ((1 : ENNReal) / 2^n) := by
  sorry
