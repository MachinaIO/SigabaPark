import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedVerifier
open SigabaNeo Cslib Pairing PuncturedPoints CertifiedOutput
open ThresholdBLSTwistCurve (generator raw)

theorem solution (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (accepted : SG.verify P.val ⟨twistPt P a,gt P (evalPoly a cs)⟩ m.val (r.val,pt P w)=true)
    (fresh : evalPoly m cs≠r) :
    let inv := pt P ((evalPoly m cs-r)⁻¹*(w-quotientEval a m cs))
    combineResult P inv (negativeCorrection P m d inv (pt P (powerTail a m d)))
      (twistPt P (h*a^(d+2))) (twistPt P h)=P.val.gt (h*a^(d+1)).val :=
  Foundations.BonehBoyen.CertifiedVerifier.extraction P a m r w h cs d accepted fresh
