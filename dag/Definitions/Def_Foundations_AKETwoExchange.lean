import Definitions.Def_Foundations_AKERegistrationDomains

/-! # AKE2 with a signed ephemeral public key
Both roles check the remote party's CA certificate. The responder checks
the initiator's signature on its ephemeral key and signs the ciphertext,
ephemeral key and initiator identity. The initiator decrypts with its
session secret and checks the responder identity inside the ciphertext.
The hypotheses cover every CA, signature and PKE length up to the respective
adversary-clock bounds; registration accepts unrestricted identities.
-/
namespace Foundations.AKETwoExchange
open SigabaNeo Cslib AKEPartner AKEOneFlows AKEClockDomains

structure User where
  id : W
  vk : W
  stamp : W

def credential (u : User) := encodeTuple [u.id,u.vk]
def initial (pk : W) := encodeTuple [pk]

noncomputable def certified (g : Config) (avk : W) (u : User) :=
  Signature.verify g.a g.CA avk (credential u) u.stamp

structure First where
  pk : W
  signature : W
  owner : User

structure Second where
  cipher : W
  signature : W
  owner : User

noncomputable def start (g : Config) (u : User) (sk : W) :=
  (PKE.keyGen g.e g.E).bind fun keys =>
    (Signature.sign g.s g.S sk (initial keys.1)).map fun stamp =>
      ((⟨keys.1,stamp,u⟩ : First),keys.2)

noncomputable def answer (g : Config) (avk : W) (u : User) (sk : W) (f : First) :
    PMF (Option (Second × W × W)) :=
  (certified g avk f.owner).bind fun ca =>
    if ca=[true] then (Signature.verify g.s g.S f.owner.vk (initial f.pk) f.signature).bind fun ok =>
      if ok=[true] then (uniformWord g.keyLen).bind fun k =>
        (PKE.enc g.e g.E f.pk (encodeTuple [k,u.id])).bind fun c =>
          (Signature.sign g.s g.S sk (signed f.pk c f.owner.id)).map fun stamp =>
            some (⟨c,stamp,u⟩,f.owner.id,k)
      else PMF.pure none
    else PMF.pure none

noncomputable def finish (g : Config) (avk esk : W) (f : First) (r : Second) :=
  (certified g avk r.owner).bind fun ca =>
    if ca=[true] then (Signature.verify g.s g.S r.owner.vk (signed f.pk r.cipher f.owner.id) r.signature).bind fun ok =>
      if ok=[true] then (PKE.dec g.e g.E esk r.cipher).map fun raw =>
        (recover g r.owner.id raw).map (fun k => (r.owner.id,k))
      else PMF.pure none
    else PMF.pure none

def pkBound (g : Config) (T : ℕ) := max T (g.E.machine PKE.Alg.keyGen).time
def One (g : Config) (T : ℕ) := Covers g.a.msgLens (2*(T+max T (g.S.machine Signature.Alg.keyGen).time)+2) ∧
  Covers g.s.msgLens (signatureBound g T (pkBound g T)) ∧ Covers g.e.msgLens (plaintextBound g T)

def ValidUser (g : Config) (T : ℕ) (ask sk : W) (u : User) := u.id.length≤T ∧
  u.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time ∧
  (u.vk,sk)∈(Signature.keyGen g.s g.S).support ∧ u.stamp∈(Signature.sign g.a g.CA ask (credential u)).support

private theorem checked (g : Config) (A : Machine 7) (avk ask sk : W) (u : User) (cover : One g A.time)
    (hc : Signature.Correct g.a g.CA) (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (valid : ValidUser g A.time ask sk u) : certified g avk u=PMF.pure [true] := by
  apply signature_check g.a g.CA hc _ _ _ _ ka _ valid.2.2.2
  apply cover.1
  obtain ⟨hi,hv,_⟩ := valid
  simp [credential,GGM.length_encodeTuple'];omega

theorem agreement (g : Config) (A : Machine 7) (cover : One g A.time)
    (avk ask skP skQ : W) (p q : User)
    (hc : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (goodP : ValidUser g A.time ask skP p) (goodQ : ValidUser g A.time ask skQ q) :
    ∀ flight∈(start g p skP).support, ∀ out∈(answer g avk q skQ flight.1).support,
      ∃ r k, out=some (r,p.id,k) ∧ finish g avk flight.2 flight.1 r=PMF.pure (some (q.id,k)) := by
  intro flight hf
  obtain ⟨keys,hkeys,hfirst⟩ := (PMF.mem_support_bind_iff ..).mp hf
  obtain ⟨sig,hsig,rfl⟩ := (PMF.mem_support_map_iff ..).mp hfirst
  have pk : keys.1.length≤pkBound g A.time := by
    unfold PKE.keyGen out2 Impl.run at hkeys
    rw [PMF.map_comp,PMF.mem_support_map_iff] at hkeys
    obtain ⟨w,hw,rfl⟩ := hkeys
    exact ((SchnorrID.length_getD_decodeTuple_le ..).trans (MLoop.length_le_time_of_mem_run _ _ _ hw)).trans (Nat.le_max_right ..)
  have signedFirst : Signature.IsMsg g.s (initial keys.1) := by
    apply cover.2.1
    simp [initial,signatureBound,GGM.length_encodeTuple'];omega
  have pc := checked g A avk ask skP p cover hc ka goodP
  have qc := checked g A avk ask skQ q cover hc ka goodQ
  intro out ho
  simp only [answer,pc,PMF.pure_bind,ite_true,signature_check g.s g.S hs _ _ _ _ goodP.2.2.1 signedFirst hsig] at ho
  obtain ⟨k,hk,rest⟩ := (PMF.mem_support_bind_iff ..).mp ho
  obtain ⟨c,hciph,rest⟩ := (PMF.mem_support_bind_iff ..).mp rest
  obtain ⟨stamp,hstamp,rfl⟩ := (PMF.mem_support_map_iff ..).mp rest
  have len := BitString.length_of_mem_support_uniformList hk
  have cq := goodQ.1
  have cp := goodP.1
  have msg : PKE.IsMsg g.e (encodeTuple [k,q.id]) := by
    apply cover.2.2
    simp [plaintextBound,GGM.length_encodeTuple'];omega
  have signedSecond : Signature.IsMsg g.s (signed keys.1 c p.id) := by
    have width := ElGamalR.length_out1_le g.E PKE.Alg.enc _ _ c hciph
    apply cover.2.1
    simp [signed,signatureBound,GGM.length_encodeTuple'];omega
  refine ⟨_,k,rfl,?_⟩
  simp only [finish,qc,PMF.pure_bind,ite_true,signature_check g.s g.S hs _ _ _ _ goodQ.2.2.1 signedSecond hstamp]
  trans (PKE.dec g.e g.E keys.2 c).map (fun _ => some (q.id,k))
  · apply Probability.PMF.map_congr_on_support
    intro raw hraw
    rw [PKE.PublicComparison.decrypt_support g.e g.E he hkeys msg hciph hraw,decrypt_pair g k q.id len msg]
    rfl
  · exact PMF.map_const _ _

end Foundations.AKETwoExchange
