import Definitions.Def_Foundations_BonehBoyenExceptionalForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalForgery
open SigabaNeo Cslib PuncturedPoints
open CertifiedOutput (gt twistPt)

theorem solution (P : CP) (hq : 3<P.val.q) (a b m r w blind : F P) (us : List (F P))
    (hr : r≠0) (nz : blind≠0) (outside : (m+a)/r∉us)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us b)⟩
      m.val (r.val,pt P w)=true) :
    ((StrongDHAnswer.stage P).M.run (StrongDHAnswer.forgedTape P b ((m+a)/r) (r*w) blind us)).support
      ⊆ SearchWrapper.sdhOK P.val b.val :=
  Foundations.BonehBoyen.ExceptionalForgery.fresh P hq a b m r w blind us hr nz outside accepted
