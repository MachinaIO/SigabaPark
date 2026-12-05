import Definitions.Def_Foundations_BonehBoyenExceptionalForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalForgery
open SigabaNeo Cslib PuncturedPoints
open CertifiedOutput (gt twistPt)

theorem solution (P : CP) (hq : 3<P.val.q) (a b h m r w n t v : F P)
    (nh : h≠0) (hr : r≠0) (ht : t≠0)
    (first : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ m.val (r.val,pt P w)=true)
    (second : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ n.val (t.val,pt P v)=true)
    (fresh : (m,r,w)≠(n,t,v)) (hit : (m+a)/r=(n+a)/t) :
    ((CollisionAnswer.stage P true).M.run (encodeTuple (CurveField.fields P.val.q [m.val,r.val,n.val,t.val]))).support
      ⊆ SearchWrapper.sdhOK P.val a.val :=
  Foundations.BonehBoyen.ExceptionalForgery.collision P hq a b h m r w n t v nh hr ht first second fresh hit
