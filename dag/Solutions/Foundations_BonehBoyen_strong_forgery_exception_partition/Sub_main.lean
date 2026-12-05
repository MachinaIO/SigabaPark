import Definitions.Def_Foundations_BonehBoyenNonceException

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NonceException
open SigabaNeo Cslib PuncturedPoints CertifiedOutput
open scoped ENNReal

theorem solution (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (journal : List (F P × F P × F P))
    (signed : ∀ t∈journal, t.2.1=evalPoly t.1 cs ∧ t.2.2*(a-t.1)+t.2.1=evalPoly a cs)
    (newSig : (m,r,w)∉journal)
    (ok : SG.verify P.val ⟨twistPt P a,gt P (evalPoly a cs)⟩ m.val (r.val,pt P w)=true) :
    (a=m ∧ P.val.encGT (P.val.pair (pt P (m^(d+1))) (twistPt P h))=P.val.gt (h*a^(d+1)).val) ∨
    (evalPoly m cs≠r ∧
      let inv := pt P ((evalPoly m cs-r)⁻¹*(w-quotientEval a m cs))
      combineResult P inv (negativeCorrection P m d inv (pt P (powerTail a m d)))
        (twistPt P (h*a^(d+2))) (twistPt P h)=P.val.gt (h*a^(d+1)).val) ∨
    (m∉journal.map Prod.fst ∧ r=evalPoly m cs) :=
  Foundations.BonehBoyen.NonceException.classified P a m r w h cs d journal signed newSig ok
