import Definitions.Def_Foundations_IDDirectSlotGame

open Foundations
open SigabaNeo Cslib IDDirectSlotPort IDRepeatedHost SchnorrID
open Foundations.IDDirectSlotGame

/-- The embedded machine never obtains a prover transcript. Initialization, return of each ordinary verifier response and the final honest key distribution agree with the unrestricted original direct impersonator. -/
theorem Foundations.IDDirectSlotGame.one_slot (p : ID.Params) (I : Impl ID.sig) (A : Machine 3) :
    (real 1 p (IDDirectPublicViews.protocol I) (machine A (IDHonestReply.limit I))).map
      (fun a => (winner a.2.2).isSome)=(ID.exp p I ID.Attack.direct A).map (fun a => a.2.won) := by
  sorry
