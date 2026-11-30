import Definitions.Def_Foundations_SigmaExpectation
/-! # Adaptive identification security from native special statistical HVZK
The key decoders and honest transcript law specify how the two interfaces encode
the same keys and conversations. The relay calls the actual Sigma simulator. -/
namespace Foundations.SigmaPassiveGame
open SigabaNeo Cslib SigmaProtocol SigmaIDSimulation SigmaShares
open scoped ENNReal
theorem reduction (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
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
  apply passive R s J p I Y T Z (fun vk c => SigmaProtocol.simulate s J (y vk) c) _
    (fun vk sk c => (honestGiven s J (x sk) (y vk) c).map fun v => encodeTuple [v.1,c,v.2])
    (fun a ha => (keys a ha).2) _ raw widths
  · intro a ha c hc
    apply SigmaExpectation.weighted
    intro E
    simp only [PMF.toOuterMeasure_map_apply]
    exact ((hz.2 _ _ (keys a ha).1 c hc) _).symm
  · intro a ha
    rw [law a ha,convLaw,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
end Foundations.SigmaPassiveGame
