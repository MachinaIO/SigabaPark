import Definitions.Def_Foundations_AKEOnlineAvailablePartners
import Definitions.Def_Foundations_AKEOnlineBlindDelivery

/-! Session ids in completed records cannot be reused. This invariant is
over the real seven-channel terminal game and its private record list. -/
namespace Foundations.AKEOnlineTerminalSessions
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineDriver AKEOnlineTickets
open AKEOnlineCipherHybrid AKEOnlineBlindDelivery

def Closed (s : Store) (i : ℕ) := ∃ st,s.sessions[i]?=some st ∧ st.phase=.closed
def roles (s : Store) := ∀ st∈s.sessions,match st.phase with
  | .leftWait _ => st.right=false
  | .rightWait _ _ _ => st.right=true
  | _ => True
def Used (s : Store) (rs : List Record) := ∀ r∈rs,Closed s r.inst.sid

structure Move (s : Store) (r : Event × Store) : Prop where
  role : roles r.2
  keep : ∀ i,Closed s i → Closed r.2 i
  finish : ∀ f,r.1.finished=some f → ¬ Closed s f.sid ∧ Closed r.2 f.sid

private theorem same (s t : Store) (ev : Event) (no : ev.finished=none)
    (eq : t.sessions=s.sessions) (rok : roles s) : Move s (ev,t) := by
  exact ⟨fun st h => rok _ (eq ▸ h),fun i h => by simpa [Closed,eq] using h,by simp [no]⟩

private theorem written (s : Store) (i : ℕ) (st : Session) (w out : W) (f : Phase) (j : ℕ) (ev : Event)
    (live : s.sessions[i]?=some st) (openPhase : st.phase≠.closed) (rok : roles s)
    (phase : match f with | .leftWait _ => st.right=false | .rightWait _ _ _ => st.right=true | _ => True)
    (ends : ∀ x,ev.finished=some x → x.sid=i ∧ f=.closed) :
    Move s (ev,write s i st f w out j) := by
  have length : i<s.sessions.length := by
    by_contra bad;rw [List.getElem?_eq_none (by omega)] at live;contradiction
  have unused : ¬Closed s i := by
    rintro ⟨z,hz,hp⟩
    rw [live] at hz;cases hz;exact openPhase hp
  constructor
  · intro a mem
    change a∈s.sessions.set i {st with phase:=f} at mem
    rcases List.mem_or_eq_of_mem_set mem with old|rfl
    · exact rok a old
    · exact phase
  · intro k old
    obtain ⟨a,hi,hp⟩ := old
    have ne : k≠i := by rintro rfl;exact unused ⟨_,hi,hp⟩
    refine ⟨a,?_,hp⟩
    change (s.sessions.set i _)[k]?=_
    simpa [List.getElem?_set,ne,Ne.symm ne] using hi
  · intro x hx
    obtain ⟨eq,closed⟩ := ends x hx
    rw [eq];refine ⟨unused,{st with phase:=f},?_,closed⟩
    change (s.sessions.set i _)[i]?=_
    simp [List.getElem?_set,length]

private theorem localRun (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W) (L : AKETicketMiss.Attempt → Option W)
    (live : s.sessions[i]?=some st) (rok : roles s) (r : Event × Store) (hr : r∈(runSession n s i st w L).support) :
    Move s r := by
  have stop (openPhase : st.phase≠.closed) : Move s (abort s i st w) :=
    written s i st w [] .closed 1 _ live openPhase rok trivial (by simp [abort,event])
  have done (p k : W) (openPhase : st.phase≠.closed) : Move s (completed s i st w p k) :=
    written s i st w [] .closed 2 _ live openPhase rok trivial (by intro x hx;cases hx;exact ⟨rfl,rfl⟩)
  cases ph : st.phase with
  | closed => simp [runSession,ph] at hr;subst r;exact same _ _ _ rfl rfl rok
  | beginSession =>
    simp only [runSession,ph] at hr
    have op : st.phase≠.closed := by rw [ph];intro h;cases h
    split at hr
    next right =>
      split at hr
      next p peer f =>
        split at hr
        · obtain ⟨q,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          exact written _ _ _ _ _ _ _ _ live op rok right (by simp [event])
        · rw [PMF.mem_support_pure_iff] at hr;subst r;exact stop op
      next => rw [PMF.mem_support_pure_iff] at hr;subst r;exact stop op
    next left =>
      obtain ⟨p,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact written _ _ _ _ _ _ _ _ live op rok (by simpa using left) (by simp [event])
  | leftWait p | rightWait _ p _ =>
    have op : st.phase≠.closed := by rw [ph];intro h;cases h
    simp only [runSession,ph,PMF.mem_support_pure_iff] at hr
    split at hr
    · subst r;exact stop op
    · rename_i a ha
      have hs := AKEOnlineBlindDelivery.attempt_session n i st w a ha
      have fields : a.sid=i ∧ a.wire=w := AKEOnlineBlindDelivery.attempt_fields n i st w a ha
      unfold resolve at hr
      split at hr <;> subst r
      · simpa [fields.1,fields.2,hs] using stop op
      · simpa [fields.1,fields.2,hs] using done a.peer _ op

private theorem opened (s : Store) (w : W) (rok : roles s) : Move s (openSession w s) := by
  unfold openSession
  split <;> repeat' split
  all_goals first | exact same _ _ _ rfl rfl rok | skip
  refine ⟨?_,?_,by simp [event]⟩
  · intro a h
    rcases List.mem_append.mp h with h|h
    · exact rok a h
    · obtain rfl := List.mem_singleton.mp h;trivial
  · rintro i ⟨a,hi,hp⟩
    have lt : i<s.sessions.length := by by_contra h;rw [List.getElem?_eq_none (by omega)] at hi;contradiction
    exact ⟨a,(List.getElem?_append_left lt).trans hi,hp⟩

theorem step (g : Scheme) (T n : ℕ) (left right : Bool) (q : Fin 7 × W) (s : Raw) (r : Event × Raw)
    (rok : roles s.1) (hr : r∈((machine g T n left right).step q s).support) : Move s.1 (r.1,r.2.1) := by
  by_cases issue : q.1=4
  · have miss : missed n q s=none := by simp [missed,AKETicketMiss.seen,issue]
    simp only [machine,miss,raw,issue,ite_true] at hr
    obtain ⟨⟨w,b⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact same _ _ _ rfl rfl rok
  by_cases send : q.1=3
  · obtain ⟨op,w⟩ := q;dsimp at send;subst op
    rw [port] at hr
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    unfold AKEOnlineBlindDelivery.route at hx
    repeat' split at hx
    all_goals first
      | rw [PMF.mem_support_pure_iff] at hx;subst x;exact same _ _ _ rfl rfl rok
      | have m := localRun n (tick s.1) _ _ _ _ (by assumption) rok x hx;exact ⟨m.role,m.keep,m.finish⟩
  have miss : missed n q s=none := by simp [missed,AKETicketMiss.seen,send]
  simp only [machine,miss,raw,send,issue,ite_false] at hr
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  unfold AKEOnlineDriver.step at hx
  simp only [send,issue,ite_false] at hx
  split at hx
  all_goals first
    | unfold enroll at hx;split at hx
      · rw [PMF.mem_support_pure_iff] at hx;subst x;exact same _ _ _ rfl rfl rok
      · obtain ⟨e,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hx
        obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm;exact same _ _ _ rfl rfl rok
    | skip
  split at hx
  · unfold enroll at hx;split at hx
    · rw [PMF.mem_support_pure_iff] at hx;subst x;exact same _ _ _ rfl rfl rok
    · obtain ⟨e,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hx
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm;exact same _ _ _ rfl rfl rok
  split at hx
  · rw [PMF.mem_support_pure_iff] at hx;subst x
    have m := opened (tick s.1) q.2 rok;exact ⟨m.role,m.keep,m.finish⟩
  · rw [PMF.mem_support_pure_iff] at hx;subst x;exact same _ _ _ rfl rfl rok

def Invariant (st : Raw × List Record) := roles st.1.1 ∧ Used st.1.1 st.2

theorem call (g : Scheme) (T n : ℕ) (left right : Bool) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Raw × List Record) (r : W × Raw × List Record) (old : Invariant s)
    (hr : r∈(deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal q s).support) :
    Invariant r.2 := by
  obtain ⟨x,hx,post⟩ := (PMF.mem_support_bind_iff ..).mp hr
  have m := step g T n left right q s.1 x old.1 hx
  have earlier : Used x.2.1 s.2 := fun rec mem => m.keep _ (old.2 rec mem)
  cases f : x.1.finished with
  | none =>
    simp only [f,PMF.mem_support_pure_iff] at post
    subst r;exact ⟨m.role,earlier⟩
  | some fin =>
    simp only [f] at post
    cases ideal
    · simp only [Bool.false_eq_true,ite_false] at post
      rw [PMF.mem_support_pure_iff] at post;subst r;exact ⟨m.role,earlier⟩
    · obtain ⟨code,_,h⟩ := (PMF.mem_support_bind_iff ..).mp post
      obtain ⟨key,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      refine ⟨m.role,?_⟩
      intro rec mem
      rcases List.mem_cons.mp mem with rfl|prior
      · exact (m.finish _ f).2
      · exact earlier rec prior

theorem reachable (g : Scheme) (T n : ℕ) (left right : Bool) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (r : W × Raw × List Record)
    (hr : r∈(A.runWith (deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Invariant r.2 := by
  exact ProbOracleComp.runWith_invariant _ Invariant (fun q s hs a t h => call _ _ _ _ _ _ _ q s (a,t) hs h)
    (A.machine.runOracle A.time input) _ ⟨by simp [roles],by simp [Used]⟩ r.1 r.2 hr

theorem fresh_sid (g : Scheme) (T n : ℕ) (left right : Bool) (s : Raw × List Record)
    (q : Fin 7 × W) (r : Event × Raw) (inv : Invariant s) (f : Finish) (hf : r.1.finished=some f)
    (hr : r∈((machine g T n left right).step q s.1).support) : ∀ rec∈s.2,rec.inst.sid≠f.sid := by
  intro rec mem eq
  apply ((step _ _ _ _ _ _ _ _ inv.1 hr).finish _ hf).1
  exact eq ▸ inv.2 rec mem

end Foundations.AKEOnlineTerminalSessions
