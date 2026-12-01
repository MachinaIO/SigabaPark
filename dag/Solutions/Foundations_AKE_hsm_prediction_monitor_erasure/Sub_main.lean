import Definitions.Def_Foundations_AKEHSMChallengeHost

open Foundations
open SigabaNeo Cslib AKEPartner AKEHSMPrequery
variable {S : Type} {ports : ℕ}
open AKEHSMChallengeHost

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W)
    (plan : Query ports → S → Action) (reply : Query ports → Option W → S → PMF (W × S))
    (A : Machine ports) (input : W) (s : S) :
    A.runWith (raw p I plan reply) input s=
      (A.runWith (oracle p I four error plan reply) input ({state:=s} : Monitor S)).map
        (fun z => (z.1,z.2.state)) := by
  exact AKEHSMChallengeHost.game p I four error plan reply A input s
