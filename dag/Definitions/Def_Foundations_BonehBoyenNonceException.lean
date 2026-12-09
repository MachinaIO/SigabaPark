import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier
import Definitions.Def_Foundations_BonehBoyenFreshForgery

/-! Exceptional SG forgeries. At any nonmaster message an accepted
nonce determines the signature point in the generator subgroup. An unseen
nonce guess has total probability at most one over the field order, even
when the query history and the proposed nonce depend on the adversary. -/
namespace Foundations.BonehBoyen.NonceException
open SigabaNeo Cslib PuncturedPoints CertifiedOutput
open scoped ENNReal

theorem classified (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (journal : List (F P × F P × F P))
    (signed : ∀ t∈journal, t.2.1=evalPoly t.1 cs ∧ t.2.2*(a-t.1)+t.2.1=evalPoly a cs)
    (newSig : (m,r,w)∉journal)
    (ok : SG.verify P.val ⟨twistPt P a,gt P (evalPoly a cs)⟩ m.val (r.val,pt P w)=true) :
    (a=m ∧ P.val.encGT (P.val.pair (pt P (m^(d+1))) (twistPt P h))=P.val.gt (h*a^(d+1)).val) ∨
    (evalPoly m cs≠r ∧
      let inv := pt P ((evalPoly m cs-r)⁻¹*(w-quotientEval a m cs))
      combineResult P inv (negativeCorrection P m d inv (pt P (powerTail a m d)))
        (twistPt P (h*a^(d+2))) (twistPt P h)=P.val.gt (h*a^(d+1)).val) ∨
    (m∉journal.map Prod.fst ∧ r=evalPoly m cs) := by
  by_cases hit : a=m
  · exact Or.inl ⟨hit,master P a h m d hit⟩
  by_cases nonce : evalPoly m cs=r
  · refine Or.inr (Or.inr ⟨?_,nonce.symm⟩)
    intro hm
    obtain ⟨⟨n,s,v⟩,hv,eq⟩ := List.mem_map.mp hm
    change n=m at eq
    subst n
    obtain ⟨hr,ev⟩ := signed (m,s,v) hv
    change s=evalPoly m cs at hr
    have hs := hr.trans nonce
    change v*(a-m)+s=evalPoly a cs at ev
    rw [hs] at hv ev
    have vw : v=w := mul_right_cancel₀ (sub_ne_zero.mpr hit)
      (add_right_cancel (ev.trans (CertifiedVerifier.sg P a _ m r w ok).symm))
    exact newSig (vw ▸ hv)
  · exact Or.inr (Or.inl ⟨nonce,CertifiedVerifier.extraction P a m r w h cs d ok nonce⟩)

theorem mass {F α : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ)
    (P : ProbOracleComp (AdaptivePolynomial.Reply F) α) (pick nonce : α → F)
    (E : α × List F → Prop) :
    (FreshForgery.reveal k P pick).toOuterMeasure
      {t | E t.1 ∧ pick t.1.1∉t.1.2 ∧ t.2=nonce t.1.1} =
    (Fintype.card F : ℝ≥0∞)⁻¹ * ((Probability.PMF.uniformOfFintype (F → F)).bind (FreshForgery.traced k P)).toOuterMeasure
      {z | E z ∧ pick z.1∉z.2} := by
  classical
  rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,ENNReal.tsum_prod',←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hz : E z ∧ pick z.1∉z.2
  · simp [Set.indicator,hz.1,hz.2,FreshForgery.unseen k P pick z (nonce z.1) hz.2]
  · by_cases he : E z
    · have hm : pick z.1∈z.2 := by by_contra h;exact hz ⟨he,h⟩
      simp [Set.indicator,hm]
    · simp [Set.indicator,he]

theorem adaptive {F : Type} [Field F] [Fintype F] [DecidableEq F] (p : Signature.Params)
    (Q : ℕ) (a : F) (read : Word → F) (encode : F × F → Word) (pk : F → Word) (A : Machine 1)
    (msg nonce : Word → F) :
    let program := FreshForgery.before p Q a read encode pk A
    (FreshForgery.reveal (Q+2) program (fun z => msg z.1)).toOuterMeasure
        {t | msg t.1.1.1∉t.1.2 ∧ t.2=nonce t.1.1.1} ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  dsimp only
  let program := FreshForgery.before p Q a read encode pk A
  have h := mass (Q+2) program (fun z => msg z.1) (fun z => nonce z.1) (fun _ => True)
  simp only [true_and] at h
  exact h.trans_le ((mul_le_mul_right (Probability.PMF.toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
end Foundations.BonehBoyen.NonceException
