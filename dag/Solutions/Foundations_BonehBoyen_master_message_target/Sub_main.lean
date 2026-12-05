import Definitions.Def_Foundations_BonehBoyenCertifiedOutput

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedOutput
open SigabaNeo Cslib Pairing PuncturedPoints

theorem solution (P : CP) (a h m : F P) (d : ℕ) (hit : a=m) :
    P.val.encGT (P.val.pair (pt P (m^(d+1))) (twistPt P h))=P.val.gt (h*a^(d+1)).val := by
  apply Foundations.BonehBoyen.CertifiedOutput.master <;> assumption
