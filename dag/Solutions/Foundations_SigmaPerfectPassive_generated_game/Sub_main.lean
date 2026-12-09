import Definitions.Def_Foundations_SigmaPerfectPassive

open Foundations
open SigabaNeo Cslib SigmaProtocol SigmaVariableRelay SigmaShares
open Foundations.SigmaPerfectPassive

/-- Boneh–Shoup, Theorem 19.15. The public simulator consumes only the runtime verification key and independently sampled challenges. Perfect special HVZK preserves the complete experiment through arbitrarily adaptive requests. -/
theorem solution (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialHVZK R s J) (Y : ℕ) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y ∧ R.encY (y a.1)=a.1)
    (views : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (A : Machine 4) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen)
    ID.exp p I ID.Attack.eavesdropping A =
      ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A) := by
  exact experiment R s J p I hz Y y x keys views A
