import Definitions.Def_Foundations_AKEHSMPrequery

open Foundations
open SigabaNeo Cslib AKEPartner AKEWireCheck
variable {ports : ℕ} {S : Type}
open AKEHSMPrequery

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (ε : ENNReal)
    (strong : Strong p I error ε) (plan : Query ports → S → Action)
    (reply : Query ports → Option W → S → PMF (W × S)) (A : Machine ports) (input : W) (s : S) :
    (A.runWith (oracle p I four error plan reply) input ({state:=s} : Monitor S)).toOuterMeasure
      {r | r.2.bad=true} ≤ (A.time.choose 2 : ℕ)*ε := by
  exact AKEHSMPrequery.risk p I four error ε strong plan reply A input s
