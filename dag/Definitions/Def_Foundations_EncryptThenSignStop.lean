import Definitions.Def_Foundations_EncryptThenSignDifference
import CslibFrontier.Probability.PMF.Map

/-! # Stopping at a strong-signature forgery in encrypt-then-sign

Boneh–Shoup Theorem 13.8, pp. 557–558. All protected sender signatures
come from the host. The local challenge log lets the forger stop immediately
on the first protected decryption discrepancy, before another signing query
can invalidate its witness. -/
namespace Foundations.EncryptThenSignStop
open Cslib EncryptThenSignIntegrity
open EncryptThenSignCCA (allowed)
open EncryptThenSignDifference (raised decrypt fresh_signature kernel)
abbrev Query := EncryptThenSignCCA.Q
abbrev Answer := EncryptThenSignCCA.Reply

noncomputable def respond (K : Keys) (b : Bool) (l : List CT) :
    (q : Query) → ProbOracleComp SigReply (Answer q)
  | .inl (m,n) => if allowed K m n then some <$> wrapEnc K true K.r K.pkE (if b then n else m)
      else pure none
  | .inr (.inl ct) => pure (decrypt K false ct l)
  | .inr (.inr (.inl x)) => wrapper K (.inr (.inl x))
  | .inr (.inr (.inr x)) => wrapper K (.inr (.inr x))

def update (l : List CT) : (q : Query) → Answer q → List CT
  | .inl _,some ct => ct::l
  | _,_ => l

/-- Project the complete signing-oracle log to the protected-challenge log. -/
theorem project (K : Keys) (b : Bool) (q : Query) (s : List Signed) :
    (ProbOracleComp.runWith (signing K) (respond K b (recipientLog K s) q) s).map
      (fun z => (z.1,recipientLog K z.2)) =
    EncryptThenSignDifference.step K b false q (recipientLog K s) := by
  rcases q with ⟨m,n⟩ | ct | x | x
  · by_cases h : allowed K m n <;>
      simp [respond,EncryptThenSignDifference.step,h,wrapEnc,encrypt,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,
        signing,ProbOracleComp.runWith_pure,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,recipientLog]
  · simp [respond,EncryptThenSignDifference.step,ProbOracleComp.runWith_pure]
  · apply (EncryptThenSignIntegrity.step K (.inr (.inl x)) s).trans
    obtain ⟨a,y,pk,m⟩ := x
    by_cases h : K.validI y && K.validM m && !(a && decide (y=K.r)) <;>
      simp only [EncryptThenSignDifference.step,EncryptThenSignCCA.modified,game,h,Bool.false_eq_true,ite_true,ite_false,PMF.pure_map,PMF.map_comp,Function.comp_def]
  · apply (EncryptThenSignIntegrity.step K (.inr (.inr x)) s).trans
    obtain ⟨a,y,pk,ct⟩ := x
    simp [EncryptThenSignDifference.step,EncryptThenSignCCA.modified,game]

theorem updates (K : Keys) (b : Bool) (q : Query) (l : List CT) (a : Answer q) (l' : List CT)
    (h : (a,l') ∈ (EncryptThenSignDifference.step K b false q l).support) : update l q a = l' := by
  rcases q with ⟨m,n⟩ | ct | ⟨x,y,pk,m⟩ | ⟨y,x,pk,ct⟩
  · by_cases ha : allowed K m n <;> simp [EncryptThenSignDifference.step,ha] at h
    · obtain ⟨v,w,_,rfl,rfl⟩ := h; rfl
    · obtain ⟨rfl,rfl⟩ := h; rfl
  · simp [EncryptThenSignDifference.step] at h
    exact h.2.symm
  · by_cases ha : K.validI y && K.validM m && !(x && decide (y=K.r)) <;>
      simp [EncryptThenSignDifference.step,EncryptThenSignCCA.modified,ha,PMF.mem_support_map_iff] at h <;> grind [update]
  · simp [EncryptThenSignDifference.step,EncryptThenSignCCA.modified] at h
    exact h.2.symm

def witness (K : Keys) (q : Query) (l : List CT) : Option Signed :=
  match q with
  | .inr (.inl ct) => if raised K q l then some ((ct.1,K.r),ct.2) else none
  | _ => none

theorem witness_none (K : Keys) (q : Query) (l : List CT) :
    (witness K q l).isSome = raised K q l := by
  rcases q with x|x|x|x <;> simp [witness,raised] <;> split <;> simp_all

theorem wins (K : Keys) (q : Query) (s : List Signed) (e : Signed)
    (h : witness K q (recipientLog K s) = some e) : sigWins K s (some e) = true := by
  rcases q with x|ct|x|x <;> simp only [witness,reduceCtorEq] at h
  split at h
  · rename_i hr
    obtain ⟨hn,hv⟩ := fresh_signature K ct s hr
    cases h; simp [sigWins,hn,hv]
  · contradiction

noncomputable def attack (K : Keys) (b : Bool) : ProbOracleComp Answer Bool →
    List CT → ProbOracleComp SigReply (Option Signed)
  | .pure _,_ => pure none
  | .liftBind (.inl n) k,l => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => attack K b (k i) l
  | .liftBind (.inr q) k,l =>
    match witness K q l with
    | some e => pure (some e)
    | none => respond K b l q >>= fun a => attack K b (k a) (update l q a)

noncomputable abbrev flagged (K : Keys) (b : Bool) := OracleComp.withBadFlag (kernel K b false)

noncomputable def outcome (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) (f : Bool) :=
  (ProbOracleComp.runWith (flagged K b) A (l,f)).map fun z => z.2.2

theorem latched (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) :
    outcome K b A l true = PMF.pure true := by
  unfold outcome
  rw [← PMF.map_const (ProbOracleComp.runWith (flagged K b) A (l,true)) true]
  apply Probability.PMF.map_congr_on_support
  rintro ⟨a,t⟩ h
  apply ProbOracleComp.runWith_invariant (flagged K b) OracleComp.FlagBad _ A (l,true) rfl a t h
  intro q st hs x st' hx
  obtain ⟨s,f⟩ := st
  change f = true at hs; subst f
  exact OracleComp.isFlagMonotone_withBadFlag _ q s _ hx

theorem stopped (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (s : List Signed) :
    (ProbOracleComp.runWith (signing K) (attack K b A (recipientLog K s)) s).map
      (fun z => sigWins K z.2 z.1) = outcome K b A (recipientLog K s) false := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [show attack K b (pure a) (recipientLog K s) = pure none from attack.eq_1 ..]
    simp [outcome,ProbOracleComp.runWith_pure,sigWins]
  | sample_bind n cont ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) s).map _ = _
    simp only [outcome,ProbOracleComp.runWith_sample_bind,PMF.map_bind] at ih ⊢
    apply Probability.PMF.bind_congr_on_support
    intro i _; exact ih i s
  | query_bind q cont ih =>
    let l := recipientLog K s
    have rhs : outcome K b (ProbOracleComp.query q >>= cont) l false =
        (EncryptThenSignDifference.step K b false q l).bind (fun z =>
          outcome K b (cont z.1) z.2 (raised K q l)) := by
      simp [outcome,flagged,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,kernel,PMF.bind_map,PMF.map_bind]
    rw [rhs]
    rw [show (ProbOracleComp.query q >>= cont) = PFunctor.FreeM.liftBind (Sum.inr q) cont from rfl,attack]
    change (ProbOracleComp.runWith (signing K) (match witness K q l with
      | some e => pure (some e)
      | none => respond K b l q >>= fun a => attack K b (cont a) (update l q a)) s).map (fun z => sigWins K z.2 z.1) = _
    cases hw : witness K q l with
    | some e =>
      have hf := witness_none K q l
      simp only [hw,Option.isSome_some] at hf
      simp [ProbOracleComp.runWith_pure,wins K q s e hw,← hf,latched,PMF.bind_const]
    | none =>
      have hf := witness_none K q l
      simp only [hw,Option.isSome_none] at hf
      rw [← project K b q s]
      simp only [ProbOracleComp.runWith_bind,PMF.map_bind,PMF.bind_map,← hf]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨a,s'⟩ ha
      have hs : (a,recipientLog K s') ∈ (EncryptThenSignDifference.step K b false q l).support := by
        rw [← project K b q s]
        exact (PMF.mem_support_map_iff ..).mpr ⟨_,ha,rfl⟩
      rw [updates K b q l a _ hs]
      exact ih a s'

noncomputable def realOne (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (((ProbOracleComp.runWith (EncryptThenSignDifference.step K b false) A []).map Prod.fst) true).toReal

noncomputable def ccaOne (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (((ProbOracleComp.runWith (EncryptThenSignCCA.host K b)
    (ProbOracleComp.simulate (EncryptThenSignCCA.handler K) A) []).map Prod.fst) true).toReal

noncomputable def forge (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (((ProbOracleComp.runWith (signing K) (attack K b A []) []).map fun z => sigWins K z.2 z.1) true).toReal

theorem bad_probability (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :
    forge K b A = EncryptThenSignDifference.bad K b A := by
  unfold forge
  rw [show ([] : List CT) = recipientLog K [] from rfl,stopped,outcome,
    ← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  rfl

/-- Unhalved differences in acceptance probabilities are charged separately
to the two strong-signature experiments, one for each fixed challenge bit. -/
theorem twoBits (K : Keys) (A : ProbOracleComp Answer Bool) :
    |realOne K false A-realOne K true A| ≤
      |ccaOne K false A-ccaOne K true A| + forge K false A + forge K true A := by
  have hf := EncryptThenSignDifference.difference K false A
  have ht := EncryptThenSignDifference.difference K true A
  change |realOne K false A-ccaOne K false A| ≤ _ at hf
  change |realOne K true A-ccaOne K true A| ≤ _ at ht
  rw [← bad_probability] at hf ht
  have h₁ := abs_sub_le (realOne K false A) (ccaOne K false A) (realOne K true A)
  have h₂ := abs_sub_le (ccaOne K false A) (ccaOne K true A) (realOne K true A)
  rw [abs_sub_comm (ccaOne K true A) (realOne K true A)] at h₂
  linarith

end Foundations.EncryptThenSignStop
