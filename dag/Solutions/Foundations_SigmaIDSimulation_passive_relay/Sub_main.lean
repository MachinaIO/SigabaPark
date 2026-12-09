import Definitions.Def_Foundations_SigmaIDSimulation

open SigabaNeo Foundations Foundations.SigmaIDSimulation Foundations.SigmaProtocol Foundations.SigmaShares
open scoped ENNReal

/-- An explicit tape adapter and the direct-game relay preserve every game event up to the clock times the per-transcript error. -/
theorem solution (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (Y T Z : ℕ) (sim : W → W → PMF (W × W)) (δ : ℝ≥0∞) (honest : W → W → W → PMF W)
    (width : ∀ a∈(ID.gen p I).support,a.1.length=Y)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=(uniformWord s.chalLen).bind (honest a.1 a.2))
    (raw : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      (J.machine Alg.simulate).run (encodeTuple [paramsWord R s,a.1,c])=
        (sim a.1 c).map (fun v => encodeTuple [v.1,v.2]))
    (widths : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      ∀ v∈(sim a.1 c).support,v.1.length=T ∧ v.2.length=Z)
    (fixed : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      IDTranscriptError.Close (honest a.1 a.2 c) ((sim a.1 c).map fun v => encodeTuple [v.1,c,v.2]) δ)
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen T Z).M
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+A.time*δ := by
  exact passive R s J p I Y T Z sim δ honest width law raw widths fixed A event
