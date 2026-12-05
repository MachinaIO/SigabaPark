import Definitions.Def_Foundations_AKETicketRefusal

/-! # Selective OnlineTTP ciphertext replacement with a private session-key journal
Both tickets may carry a dummy plaintext only when both registered identities
are honest. Every genuine or replaced issue records the real sampled key under
both authenticated wire tuples. Corrupt registrations retain their original
plaintexts, including repeated registrations and sessions with one honest peer.
-/
namespace Foundations.AKEOnlineHybridIssuer
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKEJournalHost

def keep (g : Scheme) (T : ℕ) (b : Book) (p q rP rQ : W) (u v : Keys) (z : W × Ticket × Ticket) :=
  if u.enc.length=g.cipher.keyLen ∧ u.auth.length=g.mac.keyLen ∧
      v.enc.length=g.cipher.keyLen ∧ v.auth.length=g.mac.keyLen ∧ p.length≤T ∧ q.length≤T then
    add b p q rP rQ u v z else b

noncomputable def issueWith (g : Scheme) (T n : ℕ)
    (sample : W → W → Keys → Keys → W → W → PMF (W × Ticket × Ticket))
    (w : W) (s : Store) (b : Book) :=
  let base : PMF (W × Book) := match fields 4 w with
    | some [rP,rQ,p,q] =>
      if rP.length=n ∧ rQ.length=n then match s.registry.lookup p,s.registry.lookup q with
        | some u,some v => (sample p q u v rP rQ).map (fun z =>
            (pairWord z.2.1 z.2.2 q rQ,keep g T b p q rP rQ u v z))
        | _,_ => PMF.pure ([],b)
      else PMF.pure ([],b)
    | _ => PMF.pure ([],b)
  base.map fun (out,book) => (event out,(trace s (encodeTuple [unary 3,w,out]),book))

def forget {g : Scheme} (r : Event × Host g) := (r.1,r.2.1,r.2.2.val)

theorem genuine (g : Scheme) (T n : ℕ) (C : Context g T n) (w : W) (s : Store) (b : Books g) :
    (issuance g T n C w s b).map forget=issueWith g T n (distribute g) w s b.val := by
  unfold issuance issueWith
  split
  next rp rq p q parse =>
    rw [parse]
    dsimp only
    split
    next lengths =>
      obtain ⟨hr,hs⟩ := lengths
      cases hu : s.registry.lookup p <;> cases hv : s.registry.lookup q <;>
        simp only [hr,hs,and_self,ite_true,PMF.map_comp,Function.comp_def,forget,PMF.pure_map] <;> try rfl
      apply Probability.PMF.map_congr_on_support
      intro z hz
      simp [registered,keep,hz,hr,hs]
      split <;> simp_all
    next bad => simp [bad,forget]
  next bad =>
    split <;> first | contradiction | solve | simp [forget] | grind


noncomputable def samples (g : Scheme) (s : Store) (left right : Bool)
    (p q : W) (u v : Keys) (rP rQ : W) :=
  let protect := s.honest.contains p && s.honest.contains q
  AKETicketCPA.hybrid g (AKETicketCPA.oracle g u (left && protect))
    (AKETicketCPA.oracle g v (right && protect)) u.auth v.auth p q rP rQ

theorem initial (g : Scheme) (s : Store) (p q : W) (u v : Keys) (rP rQ : W)
    (dom : g.keyLen∈g.cipher.msgLens) :
    samples g s false false p q u v rP rQ=distribute g p q u v rP rQ := by
  simpa [samples] using (AKETicketCPA.endpoints g u v p q rP rQ dom).1

theorem endpoint (g : Scheme) (s : Store) (p q : W) (u v : Keys) (rP rQ : W)
    (dom : g.keyLen∈g.cipher.msgLens) :
    samples g s true true p q u v rP rQ=
      if p∈s.honest ∧ q∈s.honest then
        ((issue g v (AKETicketCPA.dummy g) p rP rQ).bind fun tq =>
          (issue g u (AKETicketCPA.dummy g) q rP rQ).map fun tp => (tq,tp)).bind
            (fun pair => (uniformWord g.keyLen).map fun k => (k,pair))
      else distribute g p q u v rP rQ := by
  by_cases h : p∈s.honest ∧ q∈s.honest
  · simpa [samples,h,h.1,h.2] using (AKETicketCPA.endpoints g u v p q rP rQ dom).2
  · have hp : (s.honest.contains p && s.honest.contains q)=false := by simpa using h
    simpa only [samples,Bool.true_and,hp,if_neg h] using (AKETicketCPA.endpoints g u v p q rP rQ dom).1

end Foundations.AKEOnlineHybridIssuer
