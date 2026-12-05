import Definitions.Def_Foundations_BonehBoyenUnusedSlots

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.UnusedSlots
open SigabaNeo Cslib AdaptiveForgery OnlineSchedule
open scoped ENNReal

theorem solution (P : PuncturedPoints.CP) (hq : 3<P.val.q) (a b h m r w n t v : PuncturedPoints.F P)
    (nh : h≠0) (first : w*(a+m+b*r)=h) (second : v*(a+n+b*t)=h)
    (fresh : (m,r,w)≠(n,t,v)) (hit : m+b*r=n+b*t) :
    ((CollisionAnswer.stage P false).M.run (encodeTuple (CurveField.fields P.val.q [m.val,r.val,n.val,t.val]))).support
      ⊆ SearchWrapper.sdhOK P.val b.val :=
  Foundations.BonehBoyen.UnusedSlots.signed_collision P hq a b h m r w n t v nh first second fresh hit
