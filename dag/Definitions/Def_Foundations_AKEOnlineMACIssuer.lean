import Definitions.Def_Foundations_AKEOnlineTicketForgery
import Definitions.Def_Foundations_AKEOnlineAdaptiveEnrollment

/-! Adaptive issuer transaction against one real MAC challenger. The
challenger records both queries of a self-session in execution order. The
session key and both ciphertexts stay in the joint output law. -/
namespace Foundations.AKEOnlineMACIssuer
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal
open AKETicketMAC AKEClockDomains AKETicketUserHybrid
abbrev H := List (W × W) × Bool
abbrev Port := Fin 2 × W → StateT H PMF W

def chosen (T j : ℕ) (s : Store) (id : W) := decide (id∈s.honest ∧ slot T s id=j)
def signed (rec : Bool) (peer p q : W) (t : Ticket) := if rec then [(message peer p q t.cipher,t.tag)] else []

noncomputable def ticket (g : Scheme) (O : Port) (rec : Bool) (u : Keys) (k peer p q : W) (h : H) :=
  if rec then
    (Cipher.enc g.cipher g.E u.enc k).bind fun c =>
      (O (MAC.signOp,message peer p q c) h).map fun z => ((⟨c,z.1⟩ : Ticket),z.2)
  else (issue g u k peer p q).map fun t => (t,h)

theorem ticket_law (g : Scheme) (A : Machine 7) (n : ℕ) (rec : Bool) (u : Keys) (target k peer p q : W) (h : H)
    (key : rec=true → u.auth=target) (cover : Covers g.mac.msgLens (macBound g A.time n))
    (hp : peer.length≤A.time) (np : p.length≤n) (nq : q.length≤n) :
    ticket g (MAC.vqOracle g.mac g.M target) rec u k peer p q h =
      (issue g u k peer p q).map (fun t => (t,h.1++signed rec peer p q t,h.2)) := by
  cases rec
  · simp [ticket,signed]
  · have ident := key rfl
    rw [←ident]
    simp only [ticket,ite_true,issue,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    have dom := AKETicketMAC.domain g A n cover peer p q c hp np nq
      ((ElGamalR.length_out1_le g.E Cipher.Alg.enc _ _ c hc).trans (Nat.le_max_right ..))
    simp [MAC.vqOracle,dom,PMF.map_comp,Function.comp_def,signed]

noncomputable def distributeAt (g : Scheme) (O : Port) (left right : Bool)
    (u v : Keys) (P Q p q : W) (h : H) :=
  (uniformWord g.keyLen).bind fun k =>
    (ticket g O right v k P p q h).bind fun r =>
      (ticket g O left u k Q p q r.2).map fun l => ((k,r.1,l.1),l.2)

theorem distribution (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (j : ℕ) (target : W) (u v : Keys)
    (P Q p q : W) (h : H) (keys : ∀ id k,s.registry.lookup id=some k → chosen A.time j s id=true → k.auth=target)
    (lu : s.registry.lookup P=some u) (rv : s.registry.lookup Q=some v)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (hp : P.length≤A.time) (hq : Q.length≤A.time)
    (np : p.length≤n) (nq : q.length≤n) :
    let left := chosen A.time j s P
    let right := chosen A.time j s Q
    distributeAt g (MAC.vqOracle g.mac g.M target) left right u v P Q p q h=
      (distribute g P Q u v p q).map (fun z =>
        (z,(h.1++signed right P p q z.2.1)++signed left Q p q z.2.2,h.2)) := by
  dsimp only
  unfold distributeAt distribute
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k _
  rw [ticket_law g A n _ v target k P p q h (keys Q v rv) cover hp np nq,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro t _
  dsimp only [Function.comp_apply]
  rw [ticket_law g A n _ u target k Q p q _ (keys P u lu) cover hq np nq]
  simp [PMF.map_comp,Function.comp_def]

open AKEOnlineTicketForgery

theorem update_history (target u v : Keys) (left right : Bool) (p q rp rq : W) (z : W × Ticket × Ticket)
    (b : Book) (H : History) (prior : ∀ item,item∈H ↔ item∈history target b)
    (l : (left=true) ↔ u.enc=target.enc ∧ u.auth=target.auth)
    (r : (right=true) ↔ v.enc=target.enc ∧ v.auth=target.auth) :
    ∀ item,item∈(H++signed right p rp rq z.2.1)++signed left q rp rq z.2.2 ↔
      item∈history target (add b p q rp rq u v z) := by
  intro item
  have mapped (rec : Bool) (keys : Keys) (peer : W) (t : Ticket)
      (valid : (rec=true) ↔ keys.enc=target.enc ∧ keys.auth=target.auth) :
      row target (index keys peer rp rq t)=(if rec then some (message peer rp rq t.cipher,t.tag) else none) := by
    by_cases on : rec=true
    · simp [row,index,on,valid.mp on]
    · simp [row,index,on,valid.not.mp on]
  simp only [history,add,List.filterMap_cons,mapped right v p z.2.1 r,mapped left u q z.2.2 l]
  cases left <;> cases right <;> simp [signed,prior,history,or_assoc,or_left_comm,or_comm]

end Foundations.AKEOnlineMACIssuer
