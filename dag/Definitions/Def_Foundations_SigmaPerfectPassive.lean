import Definitions.Def_Foundations_SigmaVariableCost
/-! # Perfect native passive-to-direct identification reduction
Boneh–Shoup, Theorem 19.15. The public simulator consumes only the runtime
verification key and independently sampled challenges. Perfect special HVZK
preserves the complete experiment through arbitrarily adaptive requests. -/
namespace Foundations.SigmaPerfectPassive
open SigabaNeo Cslib SigmaProtocol SigmaVariableRelay SigmaShares
abbrev W := List Bool
theorem sampled (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params)
    (hz : SpecialHVZK R s J) (x : R.X) (y : R.Y) (valid : R.rel x y) :
    let P := (ID.paramsWord p).length
    let Y := (R.encY y).length
    (IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen)).run
      (IDRelayGame.input p (R.encY y))=(convLaw s J x y).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]) := by
  dsimp only
  rw [IDFixedChallengeRelay.sampled,convLaw,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have len := BitString.length_of_mem_support_uniformList hc
  have law := SigmaVariableRelay.run R s J (ID.paramsWord p) c y
  rw [len,hz.2 x y valid c len] at law
  simpa only [PMF.map_comp,Function.comp_def] using law
theorem experiment (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialHVZK R s J) (Y : ℕ) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y ∧ R.encY (y a.1)=a.1)
    (views : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (A : Machine 4) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen)
    ID.exp p I ID.Attack.eavesdropping A =
      ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A) := by
  intro P M
  unfold ID.exp
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have key := keys a ha
  have sim := sampled R s J p hz (x a.2) (y a.1) key.1
  dsimp only at sim
  rw [key.2.2,key.2.1,←views a ha] at sim
  have len : (IDRelayGame.input p a.1).length=limbs2 P Y := by
    simp [P,IDRelayGame.input,RSAHashStages.enc_len,RSAHashStages.bytes,limbs2,key.2.1];omega
  rw [show (if ID.Attack.direct.givesVk then a.1 else [])=a.1 from rfl]
  change _=(IDRelayTape.wrapper M _ _ A).runWith (SchnorrID.odir p I a.1 a.2) (IDRelayGame.input p a.1) {}
  rw [IDRelayGame.fixed_key _ _ _ _ _ _ _ len]
  have same : SchnorrID.odir p I a.1 a.2=SchnorrID.odir p I a.1 [] := by
    funext q;rcases q with ⟨o,w⟩;fin_cases o <;> rfl
  unfold IDRelayGame.realO
  rw [same]
  apply congrArg (fun O : Fin 4 × W → StateT ID.GameState PMF W => A.runWith O (IDRelayGame.input p a.1) {})
  refine (IDTranscript.relay_eq p I (fun v => M.run (IDRelayGame.input p v)) a.1 a.2 sim).trans ?_
  apply congrArg (IDTranscript.relay _ a.1)
  funext q;rcases q with ⟨o,w⟩;fin_cases o <;> rfl
end Foundations.SigmaPerfectPassive
