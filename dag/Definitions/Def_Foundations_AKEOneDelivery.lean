import Definitions.Def_Foundations_AKEOneSessions

/-! # AKE1 faithful delivery through the concurrent session handler
The responder's key is sampled inside the actual handler. Every reply in
support finishes the intended responder, and delivering the transmitted word
to the waiting initiator terminates with the same key and the reciprocal ID.
-/
namespace Foundations.AKEOneDelivery
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOnePartner AKEOneSessions

theorem begin_left (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (msg : W)
    (live : st.running=true) (role : st.right=false) (first : st.first=none) :
    deliverTo g n s i st msg=(uniformWord n).map fun nonce =>
      let f : First := ⟨nonce,st.user.cert⟩
      (event (encodeTuple [unary 0,firstWord f]),update s i {st with first:=some f} msg (firstWord f) 0) := by
  simp [deliverTo,live,role,first]

theorem faithful_delivery (g : Config) (s : State) (left right : Instance) (i j n : ℕ)
    (nonce ask : W) (p q : Public) (hlen : nonce.length=n)
    (liveL : left.running=true) (liveR : right.running=true)
    (roleL : left.right=false) (roleR : right.right=true)
    (waiting : left.first=some ⟨nonce,left.user.cert⟩)
    (hca : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (s.authority.1,ask)∈(Signature.keyGen g.a g.CA).support)
    (ks : (q.vk,right.user.signKey)∈(Signature.keyGen g.s g.S).support)
    (ke : (p.ek,left.user.decryptKey)∈(PKE.keyGen g.e g.E).support)
    (mp : Signature.IsMsg g.a (payload p)) (mq : Signature.IsMsg g.a (payload q))
    (ip : left.user.cert∈(issue g ask p).support) (iq : right.user.cert∈(issue g ask q).support)
    (me : ∀ k, k.length=g.keyLen → PKE.IsMsg g.e (encodeTuple [k,q.id]))
    (ms : ∀ k, k.length=g.keyLen → ∀ c∈(PKE.enc g.e g.E p.ek (encodeTuple [k,q.id])).support,
      Signature.IsMsg g.s (signed nonce c p.id)) :
    let f : First := ⟨nonce,left.user.cert⟩
    ∀ out∈(deliverTo g n s j right (firstWord f)).support, ∃ (r : Reply) (k : W),
      out=finish s j right (firstWord f) (replyWord r) p.id k ∧
      deliverTo g n out.2 i left (replyWord r)=PMF.pure (finish out.2 i left (replyWord r) [] q.id k) := by
  intro f out hout
  have round : firstOf (firstWord f)=some f := (network_roundtrip f ⟨[],[],left.user.cert⟩).1
  simp only [deliverTo,liveR,roleR,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,round] at hout
  have fn : f.nonce.length=n := hlen
  simp only [fn,ne_eq,not_true_eq_false,ite_false] at hout
  obtain ⟨a,ha,hout⟩ := (PMF.mem_support_bind_iff ..).mp hout
  obtain ⟨r,k,rfl,hacc⟩ := faithful g s.authority.1 ask right.user.signKey left.user.decryptKey nonce p q
    left.user.cert right.user.cert hca hs he ka ks ke mp mq ip iq me ms a ha
  simp only [PMF.mem_support_pure_iff] at hout
  subst out
  refine ⟨r,k,rfl,?_⟩
  have lr := (valid_cert g s.authority.1 ask p left.user.cert hca ka mp ip).1
  simp only [deliverTo,liveL,roleL,Bool.not_true,Bool.false_eq_true,ite_false,waiting,(network_roundtrip f r).2]
  change ((accept g s.authority.1 left.user.decryptKey nonce left.user.cert.owner.id r).bind _)=_
  rw [lr,hacc,PMF.pure_bind]

end Foundations.AKEOneDelivery
