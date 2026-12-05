import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedVerifier
open SigabaNeo Cslib Pairing PuncturedPoints CertifiedOutput
open ThresholdBLSTwistCurve (generator raw)

theorem solution (P : CP) (hq : 3<P.val.q) (a b m r w blind : F P) (us : List (F P))
    (nz : blind≠0) (fresh : m+b*r∉us)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us a)⟩
      m.val (r.val,pt P w)=true) :
    ((StrongDHAnswer.stage P).M.run (StrongDHAnswer.forgedTape P a (m+b*r) w blind us)).support
      ⊆ SearchWrapper.sdhOK P.val a.val :=
  Foundations.BonehBoyen.CertifiedVerifier.fresh_tag P hq a b m r w blind us nz fresh accepted
