import Definitions.Def_Foundations_IDFixedChallengeRelay

open SigabaNeo Foundations Foundations.IDFixedChallengeRelay
open scoped ENNReal

/-- The fixed-challenge public simulator receives the challenge, parameter header and public key. Its per-challenge error is charged once for each possible adaptive transcript query. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (w h : ℕ) (S : Machine) (δ : ℝ≥0∞)
    (honest : W → W → W → PMF W)
    (width : ∀ a∈(ID.gen p I).support,a.1.length=w)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (uniformWord h).bind (honest a.1 a.2))
    (fixed : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=h →
      IDTranscriptError.Close (honest a.1 a.2 c) (S.run (encodeTuple [c,ID.paramsWord p,a.1])) δ)
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let M := publicSampler (ID.paramsWord p).length w h S
    let N := SigmaShares.limbs2 (ID.paramsWord p).length w
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M N (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+A.time*δ := by
  exact Foundations.IDFixedChallengeRelay.reduction p I w h S δ honest width law fixed A event
