import Definitions.Def_Foundations_AKEJournalHost

/-! # Recognizing unissued authenticators on the seven-channel OnlineTTP wire
The detector reconstructs the current recipient, peer, both nonces and the
submitted ticket, then checks the private issuance journal. Its abort result
is the normal closed-session wire status and log update for the same packet.
-/
namespace Foundations.AKETicketMiss
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKETicketJournal

structure Attempt where
  sid : ℕ
  st : Session
  wire : W
  peer : W
  p : W
  q : W
  ticket : Ticket

def pending (n i : ℕ) (st : Session) (w : W) : Option Attempt := do
  match st.phase with
  | .leftWait p =>
    let [c,t,q,r] ← fields 4 w | none
    if r.length=n then return ⟨i,st,w,q,p,r,⟨c,t⟩⟩ else none
  | .rightWait peer p q =>
    let [c,t] ← fields 2 w | none
    return ⟨i,st,w,peer,p,q,⟨c,t⟩⟩
  | _ => none

def seen (n : ℕ) (z : Fin 7 × W) (s : Store) : Option Attempt := do
  if z.1≠3 then none else
  let [idx,w] ← fields 2 z.2 | none
  if idx≠unary idx.length then none else
  pending n idx.length (←s.sessions[idx.length]?) w

def missing {g : Scheme} (n : ℕ) (z : Fin 7 × W) (s : AKEJournalHost.Host g) :=
  (seen n z s.1).filter (fun a => (s.2.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)).isNone)

def denied {g : Scheme} (s : AKEJournalHost.Host g) (a : Attempt) : Event × AKEJournalHost.Host g :=
  let v := abort {s.1 with ticks:=s.1.ticks+1} a.sid a.st a.wire
  (v.1,v.2,s.2)

theorem role (n i : ℕ) (st : Session) (w peer p q : W) (t : Ticket) (len : q.length=n) :
    (st.phase=.rightWait peer p q → pending n i st (ticketWord t)=some ⟨i,st,ticketWord t,peer,p,q,t⟩) ∧
    (st.phase=.leftWait p → pending n i st (longTicket t peer q)=some ⟨i,st,longTicket t peer q,peer,p,q,t⟩) := by
  have r : fields 2 (ticketWord t)=some [t.cipher,t.tag] := AKEOnlineDriver.parse _
  have l : fields 4 (longTicket t peer q)=some [t.cipher,t.tag,peer,q] := AKEOnlineDriver.parse _
  constructor <;> intro phase <;> simp [pending,phase,r,l,len]

theorem detect {g : Scheme} (n i : ℕ) (st : Session) (w : W) (s : AKEJournalHost.Host g)
    (a : Attempt) (live : s.1.sessions[i]?=some st) (sub : pending n i st w=some a)
    (miss : s.2.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none) :
    missing n (3,encodeTuple [unary i,w]) s=some a := by
  have e : fields 2 (encodeTuple [unary i,w])=some [unary i,w] := AKEOnlineDriver.parse _
  have ui : (unary i).length=i := by simp [unary]
  simp [missing,seen,e,ui,live,sub,miss]

end Foundations.AKETicketMiss
