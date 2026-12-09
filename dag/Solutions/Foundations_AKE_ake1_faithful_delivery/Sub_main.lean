import Definitions.Def_Foundations_AKEOneDelivery

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOnePartner AKEOneSessions
open AKEOneDelivery

theorem solution (g : Config) (s : State) (left right : Instance) (i j n : ℕ)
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
  exact AKEOneDelivery.faithful_delivery g s left right i j n nonce ask p q hlen liveL liveR roleL roleR waiting hca hs he ka ks ke mp mq ip iq me ms
