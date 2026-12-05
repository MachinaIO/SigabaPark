import Definitions.Def_Foundations_AKEOnlineDriver

/-! # Identifying OnlineTTP ticket issuances in the public log
Each public TTP transcript entry exposes the request and both tickets. A
recipient lookup binds the complete MAC payload and tag to an issuance
index, including when the same user occupies both roles. Repeated requests
are indexed separately.
-/
namespace Foundations.AKEOnlinePublicIssuer
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck

def lookupKey (recipient peer rP rQ : W) (t : Ticket) : W :=
  encodeTuple [recipient,message peer rP rQ t.cipher,t.tag]

structure Ledger where
  count : ℕ := 0
  entries : List (W × ℕ) := []

def record (l : Ledger) (p q rP rQ : W) (tq tp : Ticket) : Ledger :=
  ⟨l.count+1,(lookupKey q p rP rQ tq,l.count)::(lookupKey p q rP rQ tp,l.count)::l.entries⟩

def observe (l : Ledger) (row : W) : Ledger := Id.run do
  let some [tag,req,resp] := fields 3 row | return l
  if tag≠unary 3 then return l
  let some [rP,rQ,p,q] := fields 4 req | return l
  let some [right,left] := fields 2 resp | return l
  let some [cq,tq] := fields 2 right | return l
  let some [cp,tp,q',rQ'] := fields 4 left | return l
  if q=q' ∧ rQ=rQ' then return record l p q rP rQ ⟨cq,tq⟩ ⟨cp,tp⟩
  return l

def view (wire : W) : Ledger := (AKEPublicClassifier.scan [] wire).foldl observe {}

theorem issued (l : Ledger) (p q rP rQ : W) (tq tp : Ticket) :
    observe l (encodeTuple [unary 3,request p q rP rQ,pairWord tq tp q rQ])=record l p q rP rQ tq tp := by
  have h₁ : fields 3 (encodeTuple [unary 3,request p q rP rQ,pairWord tq tp q rQ])=some [unary 3,request p q rP rQ,pairWord tq tp q rQ] := AKEOnlineDriver.parse _
  have h₂ : fields 4 (request p q rP rQ)=some [rP,rQ,p,q] := AKEOnlineDriver.parse _
  have h₃ : fields 2 (pairWord tq tp q rQ)=some [ticketWord tq,longTicket tp q rQ] := AKEOnlineDriver.parse _
  have h₄ : fields 2 (ticketWord tq)=some [tq.cipher,tq.tag] := AKEOnlineDriver.parse _
  have h₅ : fields 4 (longTicket tp q rQ)=some [tp.cipher,tp.tag,q,rQ] := AKEOnlineDriver.parse _
  simp [observe,h₁,h₂,h₃,h₄,h₅]

theorem recipients (rows : List W) (p q rP rQ : W) (tq tp : Ticket) :
    let l := view (encodeTuple rows)
    let after := view (encodeTuple (rows++[encodeTuple [unary 3,request p q rP rQ,pairWord tq tp q rQ]]))
    after.entries.lookup (lookupKey q p rP rQ tq)=some l.count ∧
    after.entries.lookup (lookupKey p q rP rQ tp)=some l.count := by
  simp only [view,AKEPublicClassifier.parse,List.foldl_append,List.foldl_cons,List.foldl_nil,issued,record]
  cases eq : (lookupKey p q rP rQ tp == lookupKey q p rP rQ tq) <;> simp [List.lookup,eq]

theorem dispatch_origin (g : Scheme) (n : ℕ) (s : Store) (rows : List W) (p q rP rQ : W) (u v : Keys)
    (prior : s.log=encodeTuple rows) (lp : rP.length=n) (lq : rQ.length=n)
    (kp : s.registry.lookup p=some u) (kq : s.registry.lookup q=some v) :
    ∀ z∈(dispatchTTP g n (request p q rP rQ) s).support, ∃ tq tp,
      z.1.output=pairWord tq tp q rQ ∧
      (view z.2.log).entries.lookup (lookupKey q p rP rQ tq)=some (view s.log).count ∧
      (view z.2.log).entries.lookup (lookupKey p q rP rQ tp)=some (view s.log).count := by
  intro z hz
  rw [ttp g n s _ _ _ _ _ _ lp lq kp kq] at hz
  obtain ⟨⟨k,tq,tp⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨tq,tp,rfl,?_⟩
  simpa [trace,prior,encodeTuple,List.flatMap_append] using recipients rows p q rP rQ tq tp

end Foundations.AKEOnlinePublicIssuer
