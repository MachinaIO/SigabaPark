import Definitions.Def_Foundations_SigmaRelayInstances

open SigabaNeo Cslib Foundations Foundations.SigmaProtocol Foundations.SigmaIDSimulation Foundations.SigmaShares Foundations.SigmaRelayInstances
open scoped ENNReal

/-- Both canonical Sigma simulators can be used as the transcript generator of the explicit adaptive direct adversary. -/
theorem solution (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialSHVZK R s J) (Y T Z : ℕ) (abi : Canonical R s J T Z) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y ∧ R.encY (y a.1)=a.1)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen T Z).M
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+
      A.time*((2:ℝ≥0∞)^s.secBits)⁻¹ := by
  exact SigmaRelayInstances.reduction R s J p I hz Y T Z abi y x keys law A event
