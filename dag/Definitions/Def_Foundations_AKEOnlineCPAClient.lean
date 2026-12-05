import Definitions.Def_Foundations_AKEOnlineBlindEnrollment

/-! All seven channels of the OnlineTTP left/right client share one masked
store. The selected long-term encryption key never enters the client. -/
namespace Foundations.AKEOnlineCPAClient
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineBlindDelivery AKEOnlineBlindIssuer AKEOnlineBlindEnrollment AKETicketUserHybrid
open AKEOnlineCipherHybrid AKEOnlinePortHybrid AKEOnlinePublicJournal AKETicketMiss

abbrev PublicState := Store × PublicBook
def expose (T j : ℕ) (s : Raw) : PublicState := (snapshot T j s.1,redact false s.2)
def output (T j : ℕ) (r : Event × Raw) := (r.1,expose T j r.2)

noncomputable def handler (g : Scheme) (T n j : ℕ) (O : AKETicketCPA.LR) (q : Fin 7 × W) (s : PublicState) :=
  if q.1=4 then issuePublic g T n j O q.2 s
  else if q.1=3 then publicPort false n q.2 s
  else if q.1=0 ∨ q.1=1 then
    (enrollPublic g T j (tick s.1) (decide (q.1=1)) q.2).map fun r => (r.1,r.2,s.2)
  else if q.1=2 then
    let r := openSession q.2 (tick s.1)
    PMF.pure (r.1,r.2,s.2)
  else PMF.pure (event [],tick s.1,s.2)

noncomputable def driver (g : Scheme) (T n j : ℕ) (O : AKETicketCPA.LR) : Driver PublicState where
  init := PMF.pure ({},[])
  publicInput _ := []
  publicLog s := s.1.log
  exposure s := {honest:=s.1.honest,corrupt:=s.1.corrupt}
  clock s := s.1.ticks
  step := handler g T n j O

private theorem maskedOpen (f : Mask) (w : W) (s : Store) :
    answer f (openSession w s)=openSession w (AKEOnlineBlindDelivery.store f s) := by
  unfold openSession
  rcases h : fields 2 w with _ | ⟨_ | ⟨id,_ | ⟨role,_ | tail⟩⟩⟩ <;> try rfl
  all_goals rcases role with _ | ⟨role,_ | extra⟩ <;> try rfl
  by_cases hon : id∈s.honest
  · have me : id∈(AKEOnlineBlindDelivery.store f s).honest := hon
    simp only [if_pos hon,if_pos me]
    rw [AKEOnlineBlindIssuer.registry_lookup]
    cases s.registry.lookup id <;> simp [answer,AKEOnlineBlindDelivery.store,session,trace]
  · have me : id∉(AKEOnlineBlindDelivery.store f s).honest := hon
    simp only [if_neg hon,if_neg me];rfl

theorem honest_open (w : W) (s : Store) :
    (openSession w s).2.honest=s.honest := by
  unfold openSession
  split <;> repeat' split
  all_goals rfl

private theorem wrote (s : Store) (i : ℕ) (st : Session) (f : Phase) (w out : W) (j : ℕ) :
    (write s i st f w out j).honest=s.honest := rfl

theorem honest_route (q : W) (n : ℕ) (s : Store) (L : Attempt → Option W) (r : Event × Store)
    (h : r∈(AKEOnlineBlindDelivery.route n s q L).support) : r.2.honest=s.honest := by
  unfold AKEOnlineBlindDelivery.route at h
  repeat' split at h
  all_goals first | (rw [PMF.mem_support_pure_iff] at h;subst r;rfl) | skip
  unfold runSession at h
  repeat' split at h
  all_goals first
    | rw [PMF.mem_support_pure_iff] at h;subst r;rfl
    | obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h;rfl
    | rw [PMF.mem_support_pure_iff] at h;subst r;unfold resolve;split <;> rfl

private theorem same_mask (T j : ℕ) (s t : Store) (h : s.honest=t.honest) :
    erase T j s=erase T j t := by
  cases s;cases t;dsimp at h;cases h;rfl

theorem step (g : Scheme) (T n j : ℕ) (hj : j≤T) (side : Bool) (k : Keys) (q : Fin 7 × W) (s : Raw)
    (domain : g.keyLen∈g.cipher.msgLens) (target : At T j s.1 k)
    (registered : AKEOnlineRegisteredJournal.Good s) (unique : determines false s.1.registry) :
    (((AKETicketUserHybrid.driver g T n (AKETicketRecipientPort.stageIndex j side)).step q s).map (output T j)) =
      handler g T n j (AKETicketCPA.oracle g k side) q (expose T j s) := by
  by_cases send : q.1=4
  · obtain ⟨op,w⟩ := q;dsimp at send;subst op
    rw [handler,if_pos rfl]
    refine Eq.trans (Probability.PMF.map_congr_on_support _ _ _ ?_) (AKEOnlineBlindIssuer.issuance g T n j k side w s.1 s.2 domain target)
    intro r hr
    obtain ⟨⟨word,book⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
  by_cases port : q.1=3
  · obtain ⟨op,w⟩ := q;dsimp at port;subst op
    simp only [AKETicketUserHybrid.driver,handler,show (3:Fin 7)≠4 by decide,ite_false,ite_true]
    refine Eq.trans (Probability.PMF.map_congr_on_support _ _ _ ?_) (AKEOnlineBlindDelivery.delivery false (erase T j s.1)
      (keeps T j s.1) g T n false false w s unique registered.covered registered.live)
    intro r hr
    rw [AKEOnlineBlindDelivery.port] at hr
    obtain ⟨r,memRoute,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have same := same_mask T j r.2 s.1 (honest_route w n (tick s.1) _ r memRoute)
    simp [output,expose,snapshot,AKEOnlineBlindDelivery.project,same]
  have miss : missed n q s=none := by simp [missed,AKETicketMiss.seen,port]
  simp only [AKETicketUserHybrid.driver,machine,miss,send,port,ite_false,raw,handler,PMF.map_comp]
  by_cases reg : q.1=0 ∨ q.1=1
  · rcases reg with reg|reg <;>
      simp only [AKEOnlineDriver.step,reg,show (0:Fin 7)≠1 by decide,show (1:Fin 7)≠0 by decide,
        ite_false,ite_true,decide_false,decide_true,true_or,or_true] <;>
      refine Eq.trans ?_ ((congrArg (PMF.map (fun (r : Event × Store) => (r.1,r.2,redact false s.2)))
        (law g T j hj (tick s.1) _ q.2))) <;> rw [PMF.map_comp] <;> rfl
  · have c0 : q.1≠0 := fun h => reg (Or.inl h)
    have c1 : q.1≠1 := fun h => reg (Or.inr h)
    simp only [AKEOnlineDriver.step,c0,c1,reg,port,send,ite_false]
    by_cases op : q.1=2
    · simp only [if_pos op,PMF.pure_map]
      have eq := maskedOpen (erase T j s.1) q.2 (tick s.1)
      have same := same_mask T j (openSession q.2 (tick s.1)).2 s.1 ( honest_open ..)
      dsimp only [tick] at same
      simp only [output,expose,snapshot,same,Function.comp_apply]
      exact congrArg PMF.pure (congrArg (fun (r : Event × Store) => (r.1,r.2,redact false s.2)) eq)
    · simp only [if_neg op,PMF.pure_map];rfl

end Foundations.AKEOnlineCPAClient
