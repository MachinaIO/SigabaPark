import Definitions.Def_Foundations_EncryptThenSignStop

/-! # Public stopping test for encrypt-then-sign confidentiality

On a fresh signature for an issued encryption component the simulator can
stop before asking the protected decryption oracle. The signature challenger
records all protected signatures, including auxiliary signing requests. -/
namespace Foundations.EncryptThenSignPublicStop
open Cslib EncryptThenSignIntegrity
open EncryptThenSignStop (Query Answer update updates project respond)
open EncryptThenSignDifference (decrypt)

def trip (K : Keys) : Query → List CT → Bool
  | .inr (.inl ct), l =>
    decide (ct ∉ l ∧ ct.1 ∈ l.map Prod.fst) && K.verify K.pkS (ct.1,K.r) ct.2
  | _, _ => false

theorem agree (K : Keys) (b : Bool) (q : Query) (l : List CT) (h : trip K q l = false) :
    EncryptThenSignDifference.step K b false q l = EncryptThenSignDifference.step K b true q l := by
  rcases q with x | ct | x | x <;> try rfl
  have proj (hm : ct ∈ l) : ct.1 ∈ l.map Prod.fst := List.mem_map_of_mem hm
  by_cases hm : ct ∈ l
  · simp [EncryptThenSignDifference.step,decrypt,hm,proj hm]
  · by_cases hc : ct.1 ∈ l.map Prod.fst
    · simp [trip,hm,hc] at h
      simp [EncryptThenSignDifference.step,decrypt,hm,hc,openCT,h]
    · simp [EncryptThenSignDifference.step,decrypt,hm,hc]

noncomputable def kernel (K : Keys) (b : Bool) (q : Query) (l : List CT) :=
  (EncryptThenSignDifference.step K b false q l).map fun z => (z.1,(z.2,trip K q l))

def witness (K : Keys) (q : Query) (l : List CT) : Option Signed :=
  match q with
  | .inr (.inl ct) => if trip K q l then some ((ct.1,K.r),ct.2) else none
  | _ => none

theorem witness_none (K : Keys) (q : Query) (l : List CT) :
    (witness K q l).isSome = trip K q l := by
  rcases q with x|ct|x|x <;> try rfl
  cases h : trip K (.inr (.inl ct)) l <;> simp [witness,h]

theorem wins (K : Keys) (q : Query) (s : List Signed) (e : Signed)
    (h : witness K q (recipientLog K s) = some e) : sigWins K s (some e) = true := by
  rcases q with x|ct|x|x <;> simp only [witness,reduceCtorEq] at h
  split at h
  · rename_i hr
    simp [trip] at hr
    have hn := fun hmem => hr.1.1 ((recorded K ct s).mpr hmem)
    have hv := hr.2
    cases h; simpa [sigWins,hv] using hn
  · contradiction

noncomputable def attack (K : Keys) (b : Bool) : ProbOracleComp Answer Bool →
    List CT → ProbOracleComp SigReply (Option Signed)
  | .pure _,_ => pure none
  | .liftBind (.inl n) k,l => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => attack K b (k i) l
  | .liftBind (.inr q) k,l =>
    match witness K q l with
    | some e => pure (some e)
    | none => respond K b l q >>= fun a => attack K b (k a) (update l q a)

noncomputable abbrev flagged (K : Keys) (b : Bool) := OracleComp.withBadFlag (kernel K b)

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
          outcome K b (cont z.1) z.2 (trip K q l)) := by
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

noncomputable def forge (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (((ProbOracleComp.runWith (signing K) (attack K b A []) []).map fun z => sigWins K z.2 z.1) true).toReal

end Foundations.EncryptThenSignPublicStop
