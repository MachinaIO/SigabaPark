import Definitions.Def_Foundations_SigmaPassiveGame

open SigabaNeo Foundations Cslib Foundations.SigmaProtocol Foundations.SigmaIDSimulation Foundations.SigmaShares
open scoped ENNReal

/-- Statistical special HVZK supplies every adaptive callback with error at most two to the negative security precision. -/
theorem solution (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialSHVZK R s J) (Y T Z : ℕ) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (raw : ∀ a∈(ID.gen p I).support,∀ c,IsChal s c →
      (J.machine Alg.simulate).run (encodeTuple [paramsWord R s,a.1,c])=
        (SigmaProtocol.simulate s J (y a.1) c).map (fun v => encodeTuple [v.1,v.2]))
    (widths : ∀ a∈(ID.gen p I).support,∀ c,IsChal s c →
      ∀ v∈(SigmaProtocol.simulate s J (y a.1) c).support,v.1.length=T ∧ v.2.length=Z)
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen T Z).M
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+
      A.time*((2:ℝ≥0∞)^s.secBits)⁻¹ := by
  exact SigmaPassiveGame.reduction R s J p I hz Y T Z y x keys law raw widths A event
