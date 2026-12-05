import Definitions.Def_Foundations_BonehBoyenExceptionalForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalForgery
open SigabaNeo Cslib PuncturedPoints
open CertifiedOutput (gt twistPt)

theorem solution (P : CP) (hq : 3<P.val.q) (a m : F P) (reveal : m+a=0) :
    ((CollisionAnswer.stage P false).M.run (encodeTuple (CurveField.fields P.val.q [m.val,1,0,0]))).support
      ⊆ SearchWrapper.sdhOK P.val a.val :=
  Foundations.BonehBoyen.ExceptionalForgery.disclosed P hq a m reveal
