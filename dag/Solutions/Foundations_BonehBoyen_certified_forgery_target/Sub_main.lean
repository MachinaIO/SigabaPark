import Definitions.Def_Foundations_BonehBoyenCertifiedOutput

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedOutput
open SigabaNeo Cslib Pairing PuncturedPoints

theorem solution (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (fresh : evalPoly m cs≠r) (verified : w*(a-m)+r=evalPoly a cs) :
    let u := (evalPoly m cs-r)⁻¹*(w-quotientEval a m cs)
    let inv := pt P u
    let corr := negativeCorrection P m d inv (pt P (powerTail a m d))
    combineResult P inv corr (twistPt P (h*a^(d+2))) (twistPt P h) =
      P.val.gt (h*a^(d+1)).val := by
  apply Foundations.BonehBoyen.CertifiedOutput.dcdh <;> assumption
