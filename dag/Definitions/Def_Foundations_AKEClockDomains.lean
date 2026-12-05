import Definitions.Def_Foundations_AKEMessageDomains
import Definitions.Def_Foundations_AKEOneDelivery

/-! # Uniform message-domain envelopes for clocked Chapter 21 experiments
For an adversary with clock T the certificate, signed transcript and plaintext
domains must include every length up to their respective bounds below.
Generated keys and ciphertexts are charged to their primitive machine clocks.
An input supplied on the wire can be as long as T. No bound is enforced at
registration; these conditions are hypotheses on the primitive instances.
-/
namespace Foundations.AKEClockDomains
open SigabaNeo SigabaNeo.Tape.Prog Cslib AKEPartner AKEOneFlows AKEOnlineTickets

def Covers (L : Finset ℕ) (B : ℕ) := ∀ l≤B,l∈L

def certBound (g : Config) (T : ℕ) := 2*(T+max T (g.E.machine PKE.Alg.keyGen).time+
  max T (g.S.machine Signature.Alg.keyGen).time)+3
def signatureBound (g : Config) (T n : ℕ) := 2*(n+max T (g.E.machine PKE.Alg.enc).time+T)+3
def plaintextBound (g : Config) (T : ℕ) := 2*(g.keyLen+T)+2

def One (g : Config) (T n : ℕ) := Covers g.a.msgLens (certBound g T) ∧
  Covers g.s.msgLens (signatureBound g T n) ∧ Covers g.e.msgLens (plaintextBound g T)

theorem credential (g : Config) (T n : ℕ) (cover : One g T n) (u : Public)
    (hi : u.id.length≤T) (he : u.ek.length≤max T (g.E.machine PKE.Alg.keyGen).time)
    (hv : u.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time) :
    Signature.IsMsg g.a (payload u) := AKEMessageDomains.bounded_certificate _ _ _ _ _ hi he hv cover.1

theorem flow (g : Config) (T n : ℕ) (cover : One g T n) (id nonce k c : W)
    (hi : id.length≤T) (hn : nonce.length≤n) (hk : k.length=g.keyLen)
    (hc : c.length≤max T (g.E.machine PKE.Alg.enc).time) :
    Signature.IsMsg g.s (signed nonce c id) ∧ PKE.IsMsg g.e (encodeTuple [k,id]) := by
  constructor
  · apply cover.2.1
    simp [signed,signatureBound,encodeTuple_cons,encodeTuple_nil];omega
  · apply cover.2.2
    simp [plaintextBound,encodeTuple_cons,encodeTuple_nil];omega

theorem authenticated_delivery (g : Config) (T n : ℕ) (cover : One g T n)
    (avk ask qsk psk nonce : W) (p q : Public) (cp cq : Cert)
    (np : p.id.length≤T) (nq : q.id.length≤T) (nn : nonce.length=n)
    (ep : p.ek.length≤max T (g.E.machine PKE.Alg.keyGen).time)
    (eq : q.ek.length≤max T (g.E.machine PKE.Alg.keyGen).time)
    (vp : p.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time)
    (vq : q.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time)
    (ha : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (ks : (q.vk,qsk)∈(Signature.keyGen g.s g.S).support)
    (ke : (p.ek,psk)∈(PKE.keyGen g.e g.E).support)
    (ip : cp∈(issue g ask p).support) (iq : cq∈(issue g ask q).support) :
    ∀ out∈(respond g avk qsk nonce cq cp).support, ∃ r k, out=some (r,p.id,k) ∧
      accept g avk psk nonce p.id r=PMF.pure (some (q.id,k)) := by
  apply AKEOneFlows.faithful g avk ask qsk psk nonce p q cp cq ha hs he ka ks ke
    (credential g T n cover p np ep vp) (credential g T n cover q nq eq vq) ip iq
  · intro k hk
    exact (flow g T n cover q.id nonce k [] nq nn.le hk (Nat.zero_le _)).2
  · intro k hk c hc
    have width := ElGamalR.length_out1_le g.E PKE.Alg.enc _ _ c hc
    exact (flow g T n cover p.id nonce k c np nn.le hk (width.trans (Nat.le_max_right ..))).1

def macBound (g : Scheme) (T n : ℕ) := 2*(T+2*n+max T (g.E.machine Cipher.Alg.enc).time)+4

theorem online_agreement (g : Scheme) (A : Machine 7) (n : ℕ)
    (domain : Covers g.mac.msgLens (macBound g A.time n)) (keyDomain : g.keyLen∈g.cipher.msgLens)
    (p q rP rQ : W) (u v : Keys) (hp : p.length≤A.time) (hq : q.length≤A.time)
    (hr : rP.length≤n) (ht : rQ.length≤n)
    (eu : u.enc.length=g.cipher.keyLen) (au : u.auth.length=g.mac.keyLen)
    (ev : v.enc.length=g.cipher.keyLen) (av : v.auth.length=g.mac.keyLen)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M) :
    ∀ out∈(distribute g p q u v rP rQ).support,
      read g v p rP rQ out.2.1=PMF.pure (some out.1) ∧ read g u q rP rQ out.2.2=PMF.pure (some out.1) := by
  have fit (w : W) (hw : w.length≤A.time) (x : Keys) (ex : x.enc.length=g.cipher.keyLen)
      (ax : x.auth.length=g.mac.keyLen) : admissible g x w rP rQ := by
    refine ⟨ex,ax,?_⟩
    intro k hk
    refine ⟨show k.length∈g.cipher.msgLens by rwa [hk],?_⟩
    intro c hc
    have width := ElGamalR.length_out1_le g.E Cipher.Alg.enc _ _ c hc
    apply domain
    simp [message,macBound,encodeTuple_cons,encodeTuple_nil];omega
  exact AKEOnlineTickets.agreement _ _ _ _ _ _ _ he hm (fit _ hq _ eu au) (fit _ hp _ ev av)

end Foundations.AKEClockDomains
