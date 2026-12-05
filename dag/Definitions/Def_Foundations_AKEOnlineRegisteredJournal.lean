import Definitions.Def_Foundations_AKEOnlineBlindDelivery
import Definitions.Def_Foundations_AKEOnlineRosterInvariant

/-! Every key used to index a guarded delivery is a real roster entry.
This holds for suspended sessions and both directions of all stored issues. -/
namespace Foundations.AKEOnlineRegisteredJournal
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineDriver AKEOnlineTickets AKETicketJournal
open AKEOnlinePublicJournal AKEOnlineCipherHybrid AKEOnlineHybridIssuer AKEWireCheck
open AKEOnlineBlindDelivery

def Live (s : Store) := ∀ st∈s.sessions,registered s.registry st.longTerm
structure Good (s : Raw) : Prop where
  live : Live s.1
  covered : covers s.1.registry s.2

private theorem lookup {r : Roster} {id : W} {u : Keys} (h : r.lookup id=some u) : registered r u := by
  refine ⟨id,?_⟩
  induction r with
  | nil => simp at h
  | cons row rs ih =>
    by_cases eq : id=row.1
    · cases row;subst id;simp [List.lookup] at h;subst u;simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h))

theorem written (s : Store) (i : ℕ) (st : Session) (f : Phase) (w out : W) (j : ℕ) (b : Book)
    (old : Good (s,b)) (key : registered s.registry st.longTerm) : Good (write s i st f w out j,b) := by
  refine ⟨?_,old.covered⟩
  intro z hz
  change z∈s.sessions.set i {st with phase:=f} at hz
  rcases List.mem_or_eq_of_mem_set hz with h|rfl
  · exact old.live _ h
  · exact key

theorem moved (s t : Store) (b : Book) (old : Good (s,b)) (keys : t.registry=s.registry)
    (sessionList : t.sessions=s.sessions) : Good (t,b) := by
  refine ⟨?_,?_⟩
  · intro u hu;rw [keys];exact old.live u (sessionList ▸ hu)
  · simpa only [keys] using old.covered

private theorem enrolled (g : Scheme) (s : Store) (b : Book) (c : Bool) (w : W) (z : Event × Store)
    (old : Good (s,b)) (hz : z∈(enroll g c w s).support) : Good (z.2,b) := by
  unfold enroll at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  · obtain ⟨e,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨m,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
    have extend (u : Keys) (h : registered s.registry u) : registered ((w,⟨e,m⟩)::s.registry) u := by
      obtain ⟨id,hm⟩ := h;exact ⟨id,List.mem_cons_of_mem _ hm⟩
    cases c <;> exact ⟨fun st hs => extend _ (old.live st hs),fun row h => extend _ (old.covered row h)⟩

private theorem opened (s : Store) (b : Book) (w : W) (old : Good (s,b)) : Good ((openSession w s).2,b) := by
  unfold openSession
  split <;> repeat' split
  all_goals first | exact old | skip
  refine ⟨?_,old.covered⟩
  intro st h
  rcases List.mem_append.mp h with h|h
  · exact old.live _ h
  · obtain rfl := List.mem_singleton.mp h
    apply lookup
    assumption

private theorem starts (g : Scheme) (n : ℕ) (s : Store) (b : Book) (i : ℕ) (st : Session) (w : W)
    (old : Good (s,b)) (key : registered s.registry st.longTerm) (z : Event × Store)
    (hz : z∈(deliverTo g n s i st w).support) : Good (z.2,b) := by
  have read (peer p q : W) (t : Ticket) (hr : z∈(consume g s i st w peer p q t).support) : Good (z.2,b) := by
    obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases k <;> exact written _ _ _ _ _ _ _ _ old key
  unfold deliverTo at hz
  repeat' split at hz
  all_goals first
    | exact read _ _ _ _ hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;first | exact old | exact written _ _ _ _ _ _ _ _ old key
    | obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact written _ _ _ _ _ _ _ _ old key

private theorem routed (n : ℕ) (s : Store) (b : Book) (w : W) (old : Good (s,b)) (z : Event × Store)
    (hz : z∈(AKEOnlineBlindDelivery.route n s w (secret b)).support) : Good (z.2,b) := by
  unfold AKEOnlineBlindDelivery.route at hz
  split at hz
  next idx msg parse =>
    split at hz
    · split at hz
      next st hh =>
        have key := old.live st (List.mem_of_getElem? hh)
        unfold runSession at hz
        repeat' split at hz
        all_goals first
          | rw [PMF.mem_support_pure_iff] at hz;subst z;first | exact old | exact written _ _ _ _ _ _ _ _ old key
          | obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact written _ _ _ _ _ _ _ _ old key
          | skip
        all_goals
          rw [PMF.mem_support_pure_iff] at hz
          rename_i a ha
          have ke : registered s.registry a.st.longTerm := by
            rw [AKEOnlineBlindDelivery.attempt_session _ _ _ _ _ ha];exact key
          unfold resolve at hz
          split at hz <;> subst z <;> exact written _ _ _ _ _ _ _ _ old ke
      next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
    · rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact old

theorem issuance (g : Scheme) (T n : ℕ) (sam : W → W → Keys → Keys → W → W → PMF (W × Ticket × Ticket))
    (w : W) (s : Store) (b : Book) (z : Event × Raw) (old : Good (s,b))
    (hz : z∈(issueWith g T n sam w s b).support) : Good z.2 := by
  obtain ⟨⟨out,book⟩,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨old.live,?_⟩
  change covers s.registry book
  repeat' split at hr
  all_goals first
    | rw [PMF.mem_support_pure_iff] at hr;cases hr;exact old.covered
    | obtain ⟨z,_,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
      cases eq;unfold keep
      split
      · apply log_covered _ _ _ _ _ _ _ _ _ old.covered <;> apply lookup <;> assumption
      · exact old.covered

private theorem ordinary (g : Scheme) (n : ℕ) (s : Raw) (q : Fin 7 × W) (z : Event × Store)
    (old : Good s) (no : q.1≠3) (skip : q.1≠4) (hz : z∈(AKEOnlineDriver.step g n q s.1).support) :
    Good (z.2,s.2) := by
  have tick' : Good (tick s.1,s.2) := moved _ _ _ old rfl rfl
  unfold AKEOnlineDriver.step at hz
  simp only [no,skip,ite_false] at hz
  split at hz
  · exact enrolled _ _ _ _ _ _ tick' hz
  split at hz
  · exact enrolled _ _ _ _ _ _ tick' hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact opened _ _ _ tick'
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact tick'

theorem step (g : Scheme) (T n stage : ℕ) (q : Fin 7 × W) (s : Raw) (z : Event × Raw)
    (old : Good s) (hz : z∈((AKETicketUserHybrid.driver g T n stage).step q s).support) : Good z.2 := by
  have ticked : Good (tick s.1,s.2) := moved _ _ _ old rfl rfl
  by_cases issue : q.1=4
  · simp only [AKETicketUserHybrid.driver,issue,ite_true,AKETicketUserHybrid.issuer] at hz
    exact issuance _ _ _ _ _ _ _ _ ticked hz
  · simp only [AKETicketUserHybrid.driver,issue,ite_false] at hz
    by_cases send : q.1=3
    · obtain ⟨op,w⟩ := q
      dsimp at send;subst op
      rw [port] at hz
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact routed _ _ _ _ ticked _ hr
    · simp [machine,missed,AKETicketMiss.seen,send,issue,raw] at hz
      obtain ⟨r,t,hr,rfl,rfl,rfl⟩ := hz
      exact ordinary g n s q (r,t) old send issue hr

theorem reachable (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (z : W × Raw × List Record)
    (hz : z∈(A.runWith (deliver (AKETicketUserHybrid.driver g T n stage) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Good z.2.1 := by
  apply ProbOracleComp.runWith_invariant _ (fun st : Raw × List Record => Good st.1) _ _ _ ?_ z.1 z.2 hz
  · intro q st hold a st' hit
    have h : st'.1∈((deliver (AKETicketUserHybrid.driver g T n stage) pf (uniformWord g.keyLen) static ideal q st).map
      (fun x => x.2.1)).support := (PMF.mem_support_map_iff ..).mpr ⟨(a,st'),hit,rfl⟩
    rw [observation] at h
    obtain ⟨x,hx,he⟩ := (PMF.mem_support_map_iff ..).mp h
    exact he ▸ step g T n stage _ _ _ hold hx
  · exact ⟨by simp [Live],by simp [covers]⟩
end Foundations.AKEOnlineRegisteredJournal
