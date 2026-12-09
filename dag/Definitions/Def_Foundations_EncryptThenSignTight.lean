import Definitions.Def_Foundations_EncryptThenSignFair
import CslibFrontier.Probability.PMF

/-! # The single-forger encrypt-then-sign confidentiality bound

The PKE adversary returns a fair bit at the first public stopping event.
Its fixed-world error costs at most half the stopping probability. Averaging
the signature forger over its own private challenge bit pays both errors. -/
namespace Foundations.EncryptThenSignTight
open Cslib EncryptThenSignIntegrity
open EncryptThenSignStop (Answer realOne ccaOne)
open EncryptThenSignFair (centered payoff monitor)
open EncryptThenSignPublicStop (attack flagged kernel outcome forge)
open Probability.PMF

noncomputable def fair (v : Bool × Bool) : PMF Bool :=
  if v.2 then uniformOfFintype Bool else PMF.pure v.1

theorem half (p : PMF (Bool × Bool)) :
    |((p.map Prod.fst) true).toReal - ((p.bind fair) true).toReal| ≤
      ((p.map Prod.snd) true).toReal / 2 := by
  simp only [← PMF.bind_pure_comp,Function.comp_def,bind_apply_toReal,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [fair, PMF.pure_apply,Probability.PMF.uniformOfFintype_apply,Fintype.card_bool]
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (p (false,true)).toReal from ENNReal.toReal_nonneg,show 0 ≤ (p (true,true)).toReal from ENNReal.toReal_nonneg]

theorem fixed (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :
    |realOne K b A - ccaOne K b (monitor K A [])| ≤ forge K b A / 2 := by
  let run := ProbOracleComp.runWith (flagged K b) A ([],false)
  let p := run.map fun z => (z.1,z.2.2)
  have hr : realOne K b A = ((p.map Prod.fst) true).toReal := by
    have h : run.map (Prod.map id Prod.fst) = ProbOracleComp.runWith (EncryptThenSignDifference.step K b false) A [] := by
      apply ProbOracleComp.runWith_withBadFlag_map_fst
      intro q l
      simp [kernel,PMF.map_comp,Function.comp_def,Prod.map_def]; exact PMF.map_id _
    unfold realOne
    rw [← h]; simp only [p,PMF.map_comp]; rfl
  have hc : ccaOne K b (monitor K A []) = ((p.bind fair) true).toReal := by
    unfold ccaOne
    rw [EncryptThenSignCCA.simulation]
    have hm := ProbOracleComp.runWith_map_state _ _ (List.map Prod.fst) (EncryptThenSignDifference.project K b) (monitor K A []) []
    have hp := congrArg (PMF.map Prod.fst) hm
    simp only [PMF.map_comp,List.map_nil] at hp
    rw [← hp]
    change (((ProbOracleComp.runWith (EncryptThenSignDifference.step K b true) (monitor K A []) []).map Prod.fst) true).toReal = _
    rw [EncryptThenSignFair.simulation]; simp only [p,PMF.bind_map]; rfl
  have hf : forge K b A = ((p.map Prod.snd) true).toReal := by
    unfold forge
    rw [show ([] : List CT) = recipientLog K [] from rfl,EncryptThenSignPublicStop.stopped]
    simp only [p,PMF.map_comp]; rfl
  rw [hr,hc,hf]
  exact half p

noncomputable def forger (K : Keys) (A : ProbOracleComp Answer Bool) : ProbOracleComp SigReply (Option Signed) :=
  ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun b => attack K b A []

noncomputable def success (K : Keys) (A : ProbOracleComp Answer Bool) :=
  (((ProbOracleComp.runWith (signing K) (forger K A) []).map fun z => sigWins K z.2 z.1) true).toReal

theorem security (K : Keys) (A : ProbOracleComp Answer Bool) :
    |realOne K false A - realOne K true A| ≤
      |ccaOne K false (monitor K A []) - ccaOne K true (monitor K A [])| + success K A := by
  have hs : success K A = (forge K false A + forge K true A) / 2 := by
    simp only [success,forger,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind,
      bind_apply_toReal,uniformOfFintype_apply,Fintype.card_bool,Fintype.sum_bool,forge]
    norm_num [ENNReal.toReal_inv]; ring
  have h₁ := abs_sub_le (realOne K false A) (ccaOne K false (monitor K A [])) (realOne K true A)
  have h₂ := abs_sub_le (ccaOne K false (monitor K A [])) (ccaOne K true (monitor K A [])) (realOne K true A)
  rw [abs_sub_comm (ccaOne K true (monitor K A [])) (realOne K true A)] at h₂
  linarith [fixed K false A, fixed K true A]

end Foundations.EncryptThenSignTight
