import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedVerifier
open SigabaNeo Cslib Pairing PuncturedPoints CertifiedOutput
open ThresholdBLSTwistCurve (generator raw)

theorem Foundations.BonehBoyen.certified_bb_verifier_extraction (P : CP) (hq : 3<P.val.q) (a b m r w blind : F P) (us : List (F P))
    (nz : blind≠0) (fresh : m+b*r∉us)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us a)⟩
      m.val (r.val,pt P w)=true) :
    ((StrongDHAnswer.stage P).M.run (StrongDHAnswer.forgedTape P a (m+b*r) w blind us)).support
      ⊆ SearchWrapper.sdhOK P.val a.val := by sorry
