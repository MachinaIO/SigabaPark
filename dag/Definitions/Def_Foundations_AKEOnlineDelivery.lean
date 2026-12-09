import Definitions.Def_Foundations_AKEOnlineDriver

/-! # Synchronizing the OnlineTTP request and the recipients' session transitions
A supported wire reply to a registered request contains two tickets from one
issuance. Feeding its components to the waiting instances completes both with
the same key and reciprocal identities, even if the recipients are the same
user. The proof uses clock-indexed MAC domain coverage and actual encryption
and MAC correctness.
-/
namespace Foundations.AKEOnlineDelivery
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEClockDomains

theorem begin (g : Scheme) (n : ℕ) (s : Store) (i j : ℕ) (left right : Session) (w rP : W)
    (ll : left.phase=.beginSession) (lr : left.right=false) (rl : right.phase=.beginSession)
    (rr : right.right=true) (len : rP.length=n) :
    deliverTo g n s i left w=(uniformWord n).map (fun r => running s i left (.leftWait r) w (encodeTuple [r,left.user])) ∧
    deliverTo g n s j right (encodeTuple [rP,left.user])=(uniformWord n).map (fun r =>
      running s j right (.rightWait left.user rP r) (encodeTuple [rP,left.user]) (request left.user right.user rP r)) := by
  have e : fields 2 (encodeTuple [rP,left.user])=some [rP,left.user] := AKEOnlineDriver.parse _
  simp [deliverTo,ll,lr,rl,rr,e,len]

theorem dispatch (g : Scheme) (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W)
    (live : s.sessions[i]?=some st) :
    step g n (3,encodeTuple [unary i,w]) s=deliverTo g n {s with ticks:=s.ticks+1} i st w := by
  have e : fields 2 (encodeTuple [unary i,w])=some [unary i,w] := AKEOnlineDriver.parse _
  simp [step,e]
  simp [unary,live]

theorem delivered (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (left right : Session) (i j : ℕ)
    (rP rQ : W) (dn : Covers g.mac.msgLens (macBound g A.time n)) (dk : g.keyLen∈g.cipher.msgLens)
    (lk : s.registry.lookup left.user=some left.longTerm) (rk : s.registry.lookup right.user=some right.longTerm)
    (lp : left.phase=.leftWait rP) (rp : right.phase=.rightWait left.user rP rQ)
    (plen : left.user.length≤A.time) (qlen : right.user.length≤A.time) (np : rP.length=n) (nq : rQ.length=n)
    (ep : left.longTerm.enc.length=g.cipher.keyLen) (ap : left.longTerm.auth.length=g.mac.keyLen)
    (eq : right.longTerm.enc.length=g.cipher.keyLen) (aq : right.longTerm.auth.length=g.mac.keyLen)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M) :
    ∀ resp∈(dispatchTTP g n (request left.user right.user rP rQ) s).support, ∃ tq tp k,
      resp.1.output=pairWord tq tp right.user rQ ∧
      (∀ pre, deliverTo g n pre j right (ticketWord tq)=PMF.pure (completed pre j right (ticketWord tq) left.user k)) ∧
      (∀ pre, deliverTo g n pre i left (longTicket tp right.user rQ)=
        PMF.pure (completed pre i left (longTicket tp right.user rQ) right.user k)) := by
  intro resp hresp
  rw [ttp g n s _ _ _ _ _ _ np nq lk rk] at hresp
  obtain ⟨⟨k,tq,tp⟩,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hresp
  obtain ⟨hq,hp⟩ := online_agreement g A n dn dk _ _ _ _ _ _ plen qlen np.le nq.le ep ap eq aq he hm _ ht
  have dr : fields 2 (ticketWord tq)=some [tq.cipher,tq.tag] := AKEOnlineDriver.parse _
  have dl : fields 4 (longTicket tp right.user rQ)=some [tp.cipher,tp.tag,right.user,rQ] := AKEOnlineDriver.parse _
  refine ⟨tq,tp,k,rfl,?_,?_⟩
  · intro pre;simp only [deliverTo,rp,dr,consume,hq,PMF.pure_map]
  · intro pre;simp only [deliverTo,lp,dl,nq,ite_true,consume,hp,PMF.pure_map]

end Foundations.AKEOnlineDelivery
