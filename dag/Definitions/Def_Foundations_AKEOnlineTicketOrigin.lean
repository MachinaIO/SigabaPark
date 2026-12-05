import Definitions.Def_Foundations_AKEOnlineDelivery

/-! # Fresh ticket submissions at the OnlineTTP delivery interface
Both waiting roles pass the submitted ciphertext and tag to the MAC checker.
For a fresh pair the mass of supported completions on the actual delivery
step is bounded by terminal verification in the recipient's MAC game.
The journal is the recipient's signing history.
-/
namespace Foundations.AKEOnlineTicketOrigin
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEClockDomains

def finished (z : Event × Store) : Bool := z.1.finished.isSome

theorem consume_law (g : Scheme) (s : Store) (i : ℕ) (st : Session) (w peer p q : W) (t : Ticket) :
    (consume g s i st w peer p q t).map finished =
      (AKEOnlineTickets.read g st.longTerm peer p q t).map Option.isSome := by
  unfold consume
  rw [PMF.map_comp]
  congr 1
  funext x
  cases x <;> rfl

theorem fresh (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (i : ℕ) (st : Session)
    (peer p q : W) (t : Ticket) (log : AKETicketMAC.Journal)
    (cover : Covers g.mac.msgLens (macBound g A.time n))
    (hp : peer.length≤A.time) (np : p.length≤n) (nq : q.length=n) (hc : t.cipher.length≤A.time)
    (unused : (message peer p q t.cipher,t.tag)∉log) (live : s.sessions[i]?=some st) :
    let goal := MAC.forgeryWins g.mac g.M st.longTerm.auth log (encodeTuple [message peer p q t.cipher,t.tag]) true
    (st.phase=.rightWait peer p q →
      ((step g n (3,encodeTuple [unary i,ticketWord t]) s).map finished) true ≤ goal) ∧
    (st.phase=.leftWait p →
      ((step g n (3,encodeTuple [unary i,longTicket t peer q]) s).map finished) true ≤ goal) := by
  have B := AKETicketMAC.fresh_check g A n cover st.longTerm peer p q t hp np nq.le hc log unused
  have er : fields 2 (ticketWord t)=some [t.cipher,t.tag] := AKEOnlineDriver.parse _
  have el : fields 4 (longTicket t peer q)=some [t.cipher,t.tag,peer,q] := AKEOnlineDriver.parse _
  constructor <;> intro role
  · rw [AKEOnlineDelivery.dispatch _ _ _ _ _ _ live]
    simpa only [deliverTo,role,er,consume_law] using B
  · rw [AKEOnlineDelivery.dispatch _ _ _ _ _ _ live]
    simpa only [deliverTo,role,el,nq,ite_true,consume_law] using B

end Foundations.AKEOnlineTicketOrigin
