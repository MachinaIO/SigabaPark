import Definitions.Def_Foundations_SaltCollisionPorts

open Foundations Foundations.SaltCollisionPorts SigabaNeo Cslib SaltedTargetRelay

theorem solution (b : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (B k : ℕ)
    (D : Machine) (sk a t o u m : W) (hk : k≤B) (hs : sk.length≤B) (ha : a.length≤B)
    (ht : t.length≤B) (ho : o.length≤B) (hu : u.length≤B) (hm : m.length≤B)
 :
    (post b s mode B k D sk).run (encodeTuple [a,t,o,u,m]) =
      (answer b s mode B k D sk a t o u m).map (fun z => encodeTuple [z.1,z.2]) := by
  exact Foundations.SaltCollisionPorts.postLaw b s mode B k D sk a t o u m hk hs ha ht ho hu hm
