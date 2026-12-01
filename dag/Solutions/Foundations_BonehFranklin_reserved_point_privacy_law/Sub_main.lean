import Definitions.Def_Foundations_BonehFranklinIndexPrivacy

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.IndexPrivacy
open SigabaNeo Cslib ROM ReservedIndex

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (idx : ℕ) (A : Machine 3) :
    (privacyExp P.val p C b A).map Prod.fst =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (A.runWith (Adaptive.reply P.val p C (hash P p (hidden P idx)) b k.1 k.2)
          (encodeTuple [IBE.paramsWord p,P.val.encTwist k.1]) ({},(β,[]),[],[])).map Prod.fst := by
  apply Foundations.BonehFranklin.IndexPrivacy.output <;> assumption
