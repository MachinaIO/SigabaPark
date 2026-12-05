import Definitions.Def_Foundations_AKEOnlineRegisteredJournal
import Definitions.Def_Foundations_AKEOnlineAdaptiveEnrollment

/-! The issuer can operate on a roster with an erased selected encryption
key. Both sides of a self-session use the same external recipient port. -/
namespace Foundations.AKEOnlineBlindIssuer
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineBlindDelivery AKEOnlinePublicJournal AKETicketUserHybrid AKEOnlineHybridIssuer
open AKETicketRecipientPort AKEOnlinePortHybrid AKETicketJournal

def erase (T j : ℕ) (s : Store) (id : W) (k : Keys) : Keys :=
  if id∈s.honest ∧ slot T s id=j then ⟨List.replicate k.enc.length false,k.auth⟩ else k

theorem keeps (T j : ℕ) (s : Store) (id : W) (k : Keys) :
    credential false (erase T j s id k)=credential false k := by unfold erase;split <;> rfl

def pubKeep (g : Scheme) (T : ℕ) (book : PublicBook) (p q rp rq : W) (u v : Keys) (z : W × Ticket × Ticket) :=
  if u.enc.length=g.cipher.keyLen ∧ u.auth.length=g.mac.keyLen ∧
    v.enc.length=g.cipher.keyLen ∧ v.auth.length=g.mac.keyLen ∧ p.length≤T ∧ q.length≤T then
    AKEOnlinePublicJournal.log book p q rp rq u.auth v.auth z else book

noncomputable def issuePublic (g : Scheme) (T n j : ℕ) (O : AKETicketCPA.LR) (w : W) (s : Store × PublicBook) :=
  let t := tick s.1
  let base : PMF (W × PublicBook) := match fields 4 w with
    | some [rp,rq,p,q] => if rp.length=n ∧ rq.length=n then match t.registry.lookup p,t.registry.lookup q with
      | some u,some v => (pair g T j t O p q u v rp rq).map fun z =>
          (pairWord z.2.1 z.2.2 q rq,pubKeep g T s.2 p q rp rq u v z)
      | _,_ => PMF.pure ([],s.2)
      else PMF.pure ([],s.2)
    | _ => PMF.pure ([],s.2)
  base.map fun r => (event r.1,trace t (encodeTuple [unary 3,w,r.1]),r.2)

private theorem regLookup (f : Mask) (r : Roster) (id : W) :
    (r.map fun (p : W × Keys) => (p.1,f p.1 p.2)).lookup id=(r.lookup id).map (f id) := by
  induction r with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨name,k⟩ := row
    by_cases h : id=name
    · subst name;simp
    · simp [List.lookup,h,beq_eq_false_iff_ne.mpr h,ih]

theorem registry_lookup (f : Mask) (s : Store) (id : W) :
    (store f s).registry.lookup id=(s.registry.lookup id).map (f id) := regLookup ..

set_option maxHeartbeats 1200000 in
private theorem sampled (g : Scheme) (T j : ℕ) (s : Store) (O : AKETicketCPA.LR) (p q rp rq : W)
    (u v : Keys) :
    let f := erase T j s
    pair g T j (tick (store f s)) O p q (f p u) (f q v) rp rq =
      pair g T j (tick s) O p q u v rp rq := by
  let f := erase T j s
  have one (z : Bool) (id : W) (a : Keys) (k peer : W) :
      recipient g T j (tick (store f s)) O z id (f id a) k peer rp rq =
      recipient g T j (tick s) O z id a k peer rp rq := by
    have eq (r : Store) (h : r.honest=s.honest) :
        (id∈r.honest ∧ slot T r id=j) ↔ id∈s.honest ∧ slot T s id=j := by simp [slot,h]
    have a1 := eq (tick s) rfl
    have a2 := eq (tick (store f s)) rfl
    by_cases h : id∈s.honest ∧ slot T s id=j
    · simp only [recipient,if_pos (a1.mpr h),if_pos (a2.mpr h),f,erase,if_pos h]
    · simp only [recipient,if_neg (a1.not.mpr h),if_neg (a2.not.mpr h),f,erase,if_neg h]
      rfl
  unfold pair
  apply Probability.PMF.bind_congr_on_support
  intro k _
  rw [one]
  apply Probability.PMF.bind_congr_on_support
  intro t _
  rw [one];rfl

private theorem kept (g : Scheme) (T j : ℕ) (s : Store) (b : Book) (p q rp rq : W)
    (u v : Keys) (z : W × Ticket × Ticket) :
    pubKeep g T (redact false b) p q rp rq (erase T j s p u) (erase T j s q v) z =
      redact false (keep g T b p q rp rq u v z) := by
  have auth (id : W) (k : Keys) : (erase T j s id k).auth=k.auth := keeps ..
  have len (id : W) (k : Keys) : (erase T j s id k).enc.length=k.enc.length := by unfold erase;split <;> simp
  simp only [pubKeep,auth,len,keep]
  split <;> rfl

set_option maxHeartbeats 2000000 in
theorem issuance (g : Scheme) (T n j : ℕ) (target : Keys) (side : Bool) (w : W) (s : Store) (b : Book)
    (domain : g.keyLen∈g.cipher.msgLens) (selected : At T j s target) :
    let f := erase T j s
    ((AKETicketUserHybrid.driver g T n (stageIndex j side)).step (4,w) (s,b)).map (AKEOnlineBlindDelivery.project false f) =
      issuePublic g T n j (AKETicketCPA.oracle g target side) w (store f s,redact false b) := by
  have tgt : At T j (tick s) target := selected
  let O := AKETicketCPA.oracle g target side
  change ((AKETicketUserHybrid.issuer g T n (stageIndex j side) w (tick s) b).map _)=_
  rw [←issuer_law g T n j target side w (tick s) b domain tgt]
  simp only [call,issueWith,issuePublic,PMF.map_comp]
  have yes (id : W) : (tick (store (erase T j s) s)).registry.lookup id =
      (s.registry.lookup id).map (erase T j s id) := regLookup .. 
  rcases h : fields 4 w with _ | ⟨_ | ⟨rp,_ | ⟨rq,_ | ⟨p,_ | ⟨q,_ | more⟩⟩⟩⟩⟩ <;> try (simp only [PMF.pure_map];rfl)
  by_cases len : rp.length=n ∧ rq.length=n
  swap
  · simp only [if_neg len,PMF.pure_map];rfl
  simp only [if_pos len,yes]
  have sr (id : W) : (tick s).registry.lookup id=s.registry.lookup id := rfl
  simp only [sr]
  cases u : s.registry.lookup p <;> cases v : s.registry.lookup q <;>
    simp only [u,v,Option.map_none,Option.map_some,PMF.pure_map,PMF.map_comp,Function.comp_def] <;> try rfl
  rename_i a d
  rw [sampled]
  apply Probability.PMF.map_congr_on_support
  intro z _
  exact congrArg (fun b' => (event (pairWord z.2.1 z.2.2 q rq),
    trace (tick (store (erase T j s) s)) (encodeTuple [unary 3,w,pairWord z.2.1 z.2.2 q rq]),b'))
    (kept g T j s b p q rp rq a d z).symm

end Foundations.AKEOnlineBlindIssuer
