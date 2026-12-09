import Definitions.Def_Foundations_AKEROMTargetHost

open Foundations
open SigabaNeo Cslib AKEPartner
open AKEROMTargetHost

theorem solution (p : ROM.Params) (x v : W) (A : Machine 2) (input : W) (s : ROM.State) :
    (A.runWith (fun q t => step p x v (q.1==1) q.2 t) input (start s x)).map
      (fun r => (r.1,realize x v r.2)) =
      A.runWith (fun q t => ROM.hash p (q.1==1) q.2 t) input (ROM.program (ROM.record false s x) x v) := by
  exact AKEROMTargetHost.adaptive p x v A input s
