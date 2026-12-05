import Definitions.Def_Foundations_BonehBoyenCollisionAnswer

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CollisionAnswer
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot CurveField PuncturedPoints

theorem solution (P : CP) (hq : 3<P.val.q) (second : Bool) (a m r n t : F P)
    (fresh : (m,r)≠(n,t))
    (collision : if second then r≠0 ∧ t≠0 ∧ (m+a)/r=(n+a)/t else m+a*r=n+a*t) :
    (stage P second).M.cost≤(stage P second).bound ∧
    ((stage P second).M.run (encodeTuple (fields P.val.q [m.val,r.val,n.val,t.val]))).support ⊆
      SearchWrapper.sdhOK P.val a.val :=
  Foundations.BonehBoyen.CollisionAnswer.accepted P hq second a m r n t fresh collision
