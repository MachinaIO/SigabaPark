import Definitions.Def_Foundations_AKEOnlineTicketForgery

/-! On a detected journal miss the entire seven-channel delivery, including
its updated session and public transcript, is determined by the ticket read. -/
namespace Foundations.AKEOnlineMissRead
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKEOnlineDriver AKETicketJournal
open AKEJournalHost AKETicketMiss AKEWireCheck

def result (s : Store) (a : Attempt) (k : Option W) := match k with
  | some v => completed s a.sid a.st a.wire a.peer v
  | none => abort s a.sid a.st a.wire

theorem receive_read (g : Scheme) (n i : ℕ) (s : Store) (b : Books g) (st : Session) (w : W) (a : Attempt)
    (pendingCall : pending n i st w=some a)
    (absent : b.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none) :
    AKEJournalHost.receive g n s b i st w=
      (AKEOnlineTickets.read g a.st.longTerm a.peer a.p a.q a.ticket).map (result s a) := by
  unfold pending at pendingCall
  split at pendingCall
  next p phase =>
    cases parse : fields 4 w with
    | none => simp [parse] at pendingCall
    | some xs =>
      simp only [parse,bind,Option.bind] at pendingCall
      split at pendingCall
      next c t peer q eq =>
        split at pendingCall
        next len =>
          cases pendingCall
          simp [AKEJournalHost.receive,phase,parse,len,cached,absent,consume,result] <;> rfl
        next => contradiction
      next => contradiction
  next peer p q phase =>
    cases parse : fields 2 w with
    | none => simp [parse] at pendingCall
    | some xs =>
      simp only [parse,bind,Option.bind] at pendingCall
      split at pendingCall
      next c t eq =>
        cases pendingCall
        simp [AKEJournalHost.receive,phase,parse,cached,absent,consume,result] <;> rfl
      next => contradiction
  next => contradiction

def delivered {g : Scheme} (s : Host g) (a : Attempt) (k : Option W) : Event × Host g :=
  let r := result {s.1 with ticks:=s.1.ticks+1} a k
  (r.1,r.2,s.2)

theorem call_read (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (s : Host g) (a : Attempt)
    (miss : missing n q s=some a) :
    AKEJournalHost.step g T n C q s=(AKEOnlineTickets.read g a.st.longTerm a.peer a.p a.q a.ticket).map (delivered s a) := by
  obtain ⟨present,absent⟩ := Option.filter_eq_some_iff.mp miss
  have absent' : s.2.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none := by simpa using absent
  unfold seen at present
  split at present
  · contradiction
  next port =>
    have op : q.1=3 := by simpa using port
    cases f : fields 2 q.2 with
    | none => simp [f] at present
    | some xs =>
      simp only [f,bind,Option.bind] at present
      split at present
      next _ idx w =>
        split at present
        · contradiction
        next canon =>
          have ix : idx=unary idx.length := by simpa using canon
          cases live : s.1.sessions[idx.length]? with
          | none => simp [live] at present
          | some st =>
            simp only [live,Option.bind] at present
            simp only [AKEJournalHost.step,op,show (3:Fin 7)≠4 by decide,ite_false,ite_true,AKEJournalHost.route,f,if_pos ix,live,
              receive_read g n idx.length {s.1 with ticks:=s.1.ticks+1} s.2 st w a present absent',PMF.map_comp,Function.comp_def] <;> rfl
      next => contradiction

theorem finished {g : Scheme} (s : Host g) (a : Attempt) (k : Option W) :
    (delivered s a k).1.finished.isSome=k.isSome := by cases k <;> rfl
end Foundations.AKEOnlineMissRead
