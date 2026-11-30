import Definitions.Def_Foundations_EncryptThenSignPublicStop

/-! # A fair-bit confidentiality simulator at the public stopping time

The same wrapper runs in both challenge worlds. Its output equals a fair
bit on flagged transcripts and the adversary's output on all others. -/
namespace Foundations.EncryptThenSignFair
open Cslib EncryptThenSignIntegrity
open EncryptThenSignStop (Query Answer update updates)
open EncryptThenSignPublicStop (trip kernel flagged)
open EncryptThenSignDifference (step)

noncomputable def monitor (K : Keys) : ProbOracleComp Answer Bool → List CT → ProbOracleComp Answer Bool
  | .pure a,_ => pure a
  | .liftBind (.inl n) k,l => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => monitor K (k i) l
  | .liftBind (.inr q) k,l => if trip K q l then ProbOracleComp.sample (ProbComp.uniform Bool)
      else ProbOracleComp.query q >>= fun a => monitor K (k a) (update l q a)

noncomputable def payoff (z : Bool × (List CT × Bool)) : PMF Bool :=
  if z.2.2 then Probability.PMF.uniformOfFintype Bool else PMF.pure z.1

noncomputable def centered (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) (f : Bool) :=
  (ProbOracleComp.runWith (flagged K b) A (l,f)).bind payoff

theorem latched (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) :
    centered K b A l true = Probability.PMF.uniformOfFintype Bool := by
  unfold centered
  rw [← PMF.bind_const (ProbOracleComp.runWith (flagged K b) A (l,true)) (Probability.PMF.uniformOfFintype Bool)]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨a,t⟩ h
  have hf : OracleComp.FlagBad t := by
    apply ProbOracleComp.runWith_invariant (flagged K b) OracleComp.FlagBad _ A (l,true) rfl a t h
    intro q st hs x st' hx
    obtain ⟨s,f⟩ := st
    change f = true at hs; subst f
    exact OracleComp.isFlagMonotone_withBadFlag _ q s _ hx
  simp [payoff,show t.2 = true from hf]

theorem simulation (K : Keys) (b strong : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) :
    (ProbOracleComp.runWith (step K b strong) (monitor K A l) l).map Prod.fst =
      centered K b A l false := by
  induction A using ProbOracleComp.induction generalizing l with
  | pure a =>
    rw [show monitor K (pure a) l = pure a from monitor.eq_1 ..]
    simp [centered,payoff,ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) l).map _ = _
    simp only [centered,ProbOracleComp.runWith_sample_bind,PMF.map_bind,PMF.bind_bind] at ih ⊢
    apply Probability.PMF.bind_congr_on_support
    exact fun i _ => ih i l
  | query_bind q k ih =>
    have rhs : centered K b (ProbOracleComp.query q >>= k) l false =
        (step K b false q l).bind (fun z => centered K b (k z.1) z.2 (trip K q l)) := by
      simp [centered,flagged,kernel,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_map,PMF.bind_bind]
    rw [rhs,show (ProbOracleComp.query q >>= k) = PFunctor.FreeM.liftBind (Sum.inr q) k from rfl,monitor]
    cases ht : trip K q l with
    | true =>
      simp [latched,ProbOracleComp.runWith_sample,ProbComp.eval_uniform,PMF.bind_const,PMF.map_comp,Function.comp_def]
      exact PMF.map_id _
    | false =>
      have he : step K b strong q l = step K b false q l := by
        cases strong
        · rfl
        · exact (EncryptThenSignPublicStop.agree K b q l ht).symm
      simp only [Bool.false_eq_true,ite_false,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,he]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨a,l'⟩ ha
      rw [updates K b q l a l' ha]
      exact ih a l'

end Foundations.EncryptThenSignFair
