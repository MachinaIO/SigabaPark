import Definitions.Def_Foundations_FDHROM
import Definitions.Def_Foundations_ROMProgramming

/-! # Embedding a public one-way challenge at a designated FDH message
The reduction answers hash requests at the target directly with its challenge
and records any signing request there. Off target it lazily samples preimages.
For every adaptive client, unsigned-target transcripts agree exactly with the
honest preimage game seeded with the secret inverse. -/
namespace Foundations.FDHTargetEmbedding
open SigabaNeo Cslib ROM FDHROM

def seeded (s : State) (m x : Word) : State := {s with table := s.table ++ [(m,x)]}

noncomputable def handler (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m y sign : Word) (q : Fin 2 × Word) : Game Word := fun s =>
  if q.2=m then
    if isPublic q then PMF.pure (((s.table.lookup m).map f).getD y,record true s m)
    else if allowed m then PMF.pure ((s.table.lookup m).getD sign,record false s m)
    else PMF.pure ([],s)
  else simulated h allowed f q s

theorem off (h : ROM.Params) (q m x : Word) (s : State) (b : Bool) (diff : q≠m) :
    (hash h b q s).map (Prod.map id (fun t => seeded t m x)) = hash h b q (seeded s m x) := by
  have look : (seeded s m x).table.lookup q = s.table.lookup q := by
    simp [seeded,List.lookup_append,List.lookup,beq_eq_false_iff_ne.mpr diff]
  by_cases len : q.length ≤ h.maxInput
  · cases hs : s.table.lookup q with
    | none => rw [hash_fresh _ _ _ _ len hs,hash_fresh _ _ _ _ len (look.trans hs),PMF.map_comp]; cases b <;> rfl
    | some v => rw [hash_hit _ _ _ _ _ len hs,hash_hit _ _ _ _ _ len (look.trans hs),PMF.pure_map]; cases b <;> rfl
  · cases b <;> simp [ROM.hash,len,record,seeded]

theorem represent (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m x : Word) (valid : m.length≤h.maxInput) (q : Fin 2 × Word) (s : State) :
    (handler h allowed f m (f x) x q s).map (Prod.map id (fun t => seeded t m x)) =
      simulated h allowed f q (seeded s m x) := by
  by_cases target : q.2=m
  · have hit : (seeded s m x).table.lookup m = some ((s.table.lookup m).getD x) := by
      simp [seeded,List.lookup_append,List.lookup]
    cases pub : isPublic q <;> cases adm : allowed m <;> cases hs : s.table.lookup m <;>
      simp [handler,simulated,pub,adm,target,valid,hash_hit h true m _ _ valid hit,hash_hit h false m _ _ valid hit,hs] <;> rfl
  · have comm (b : Bool) := off h q.2 m x s b target
    cases pub : isPublic q
    · by_cases adm : allowed q.2 && decide (q.2.length≤h.maxInput)
      · simpa [handler,simulated,target,pub,adm] using comm false
      · simp [handler,simulated,target,pub,adm]
    · simp only [handler,if_neg target,simulated,pub,ite_true,PMF.map_comp]
      rw [←comm true,PMF.map_comp]
      rfl

theorem log_preserved (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m y sign : Word) (q : Fin 2 × Word) (s : State) (r : Word × State)
    (old : m ∈ s.schemeLog) (hr : r ∈ (handler h allowed f m y sign q s).support) :
    m ∈ r.2.schemeLog := by
  have hashKeep (b : Bool) (v : Word × State) (hv : v ∈ (hash h b q.2 s).support) : m∈v.2.schemeLog := by
    unfold ROM.hash at hv
    split at hv
    · obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      cases b <;> simp_all [record]
    · rw [PMF.mem_support_pure_iff] at hv
      subst v
      cases b <;> simp_all [record]
  unfold handler at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; simpa [hr,record] using old
    · split at hr <;> rw [PMF.mem_support_pure_iff] at hr <;> simp [hr,record,old]
  · unfold simulated at hr
    split at hr
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact hashKeep true z hz
    · split at hr
      · exact hashKeep false r hr
      · rw [PMF.mem_support_pure_iff] at hr; simpa [hr] using old

theorem untilSigned (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (m x : Word) :
    ProbOracleComp.IdenticalUntilBad (handler h allowed f m (f x) x)
      (handler h allowed f m (f x) []) (fun s => m ∈ s.schemeLog) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  constructor
  · intro q s _ a t good
    by_cases target : q.2=m <;> cases pub : isPublic q <;> cases adm : allowed m <;>
      simp [handler,target,pub,adm]
    have diff (v : Word) : (a,t) ≠ (v,record false s m) := by
      intro eq
      have st := (Prod.mk.inj eq).2
      exact good (by simp [st,record])
    simp only [PMF.pure_apply,ite_eq_right (diff _)]
  · intros; apply log_preserved <;> assumption
  · intros; apply log_preserved <;> assumption

end Foundations.FDHTargetEmbedding
