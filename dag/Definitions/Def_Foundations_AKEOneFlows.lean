import Definitions.Def_Foundations_PKEPublicComparison
import Definitions.Def_Foundations_Signature
import Definitions.Def_Foundations_AKEPartner
import Definitions.Def_Foundations_CPACipher

/-! # The certified two-flow encryption-based AKE1 protocol
Boneh–Shoup, Fig. 21.1, pp. 858–859. A certified identity binds both public
keys. The responder signs the nonce, ciphertext and initiator identity. The
initiator also checks the identity inside the decrypted message.
-/
namespace Foundations.AKEOneFlows
open SigabaNeo Cslib AKEPartner

structure Config where
  e : PKE.Params
  E : Impl PKE.sig
  s : Signature.Params
  S : Impl Signature.sig
  a : Signature.Params
  CA : Impl Signature.sig
  keyLen : ℕ

structure Public where
  id : W
  ek : W
  vk : W
  deriving DecidableEq

def payload (u : Public) := encodeTuple [u.id,u.ek,u.vk]
structure Cert where
  owner : Public
  stamp : W
  deriving DecidableEq

structure Reply where
  cipher : W
  signature : W
  cert : Cert
  deriving DecidableEq

def signed (nonce cipher initiator : W) := encodeTuple [nonce,cipher,initiator]
noncomputable def issue (g : Config) (ask : W) (u : Public) :=
  (Signature.sign g.a g.CA ask (payload u)).map (Cert.mk u)
noncomputable def check (g : Config) (avk : W) (c : Cert) :=
  Signature.verify g.a g.CA avk (payload c.owner) c.stamp

noncomputable def respond (g : Config) (avk sk nonce : W) (us them : Cert) :
    PMF (Option (Reply × W × W)) :=
  (check g avk them).bind fun b =>
    if b=[true] then (uniformWord g.keyLen).bind fun k =>
      (PKE.enc g.e g.E them.owner.ek (encodeTuple [k,us.owner.id])).bind fun c =>
        (Signature.sign g.s g.S sk (signed nonce c them.owner.id)).map fun sig =>
          some (⟨c,sig,us⟩,them.owner.id,k)
    else PMF.pure none

noncomputable def recover (g : Config) (peer raw : W) : Option W := do
  let msg ← PKE.decodeResult g.e raw
  let fields ← decodeArgs 2 msg
  match fields with
  | [k,id] => if k.length=g.keyLen ∧ id=peer then some k else none
  | _ => none

noncomputable def accept (g : Config) (avk sk nonce id : W) (r : Reply) : PMF (Option (W × W)) :=
  (check g avk r.cert).bind fun b =>
    if b=[true] then
      (Signature.verify g.s g.S r.cert.owner.vk (signed nonce r.cipher id) r.signature).bind fun ok =>
        if ok=[true] then (PKE.dec g.e g.E sk r.cipher).map fun raw =>
          (recover g r.cert.owner.id raw).map (fun k => (r.cert.owner.id,k))
        else PMF.pure none
    else PMF.pure none

theorem signature_check (p : Signature.Params) (I : Impl Signature.sig) (correct : Signature.Correct p I)
    (vk sk msg sig : W) (hk : (vk,sk)∈(Signature.keyGen p I).support) (hm : Signature.IsMsg p msg)
    (hs : sig∈(Signature.sign p I sk msg).support) :
    Signature.verify p I vk msg sig=PMF.pure [true] := by
  have law := ElGamal.eq_pure_of_apply_eq_one (correct (vk,sk) hk msg hm)
  have support : (Signature.verify p I vk msg sig).support = {[true]} := by
    apply Set.eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨(Signature.verify ..).support_nonempty,?_⟩
    intro b hb
    have h : b∈(Signature.verifyLaw p I vk sk msg).support := (PMF.mem_support_bind_iff ..).mpr ⟨sig,hs,hb⟩
    rwa [law,PMF.mem_support_pure_iff] at h
  have h := (PMF.apply_eq_one_iff ..).mpr support
  exact ElGamal.eq_pure_of_apply_eq_one h

theorem valid_cert (g : Config) (vk sk : W) (u : Public) (c : Cert)
    (hc : Signature.Correct g.a g.CA) (hk : (vk,sk)∈(Signature.keyGen g.a g.CA).support)
    (hm : Signature.IsMsg g.a (payload u)) (hs : c∈(issue g sk u).support) :
    c.owner=u ∧ check g vk c=PMF.pure [true] := by
  obtain ⟨sig,h,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  exact ⟨rfl,signature_check g.a g.CA hc vk sk _ sig hk hm h⟩

theorem decrypt_pair (g : Config) (k id : W) (hk : k.length=g.keyLen)
    (hm : PKE.IsMsg g.e (encodeTuple [k,id])) :
    recover g id (PKE.encResult (some (encodeTuple [k,id])))=some k := by
  have parse : decodeArgs 2 (encodeTuple [k,id])=some [k,id] := CPACipher.decodeArgs_encodeTuple [k,id]
  simp [recover,PKE.encResult,PKE.decodeResult,hm,hk,parse]

theorem faithful (g : Config) (avk ask qsk psk nonce : W) (p q : Public) (cp cq : Cert)
    (hca : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (ks : (q.vk,qsk)∈(Signature.keyGen g.s g.S).support)
    (ke : (p.ek,psk)∈(PKE.keyGen g.e g.E).support)
    (mp : Signature.IsMsg g.a (payload p)) (mq : Signature.IsMsg g.a (payload q))
    (ip : cp∈(issue g ask p).support) (iq : cq∈(issue g ask q).support)
    (me : ∀ k, k.length=g.keyLen → PKE.IsMsg g.e (encodeTuple [k,q.id]))
    (ms : ∀ k, k.length=g.keyLen → ∀ c∈(PKE.enc g.e g.E p.ek (encodeTuple [k,q.id])).support,
      Signature.IsMsg g.s (signed nonce c p.id)) :
    ∀ out∈(respond g avk qsk nonce cq cp).support, ∃ r k, out=some (r,p.id,k) ∧
      accept g avk psk nonce p.id r=PMF.pure (some (q.id,k)) := by
  obtain ⟨op,vp⟩ := valid_cert g avk ask p cp hca ka mp ip
  obtain ⟨oq,vq⟩ := valid_cert g avk ask q cq hca ka mq iq
  intro out ho
  rw [respond,vp,PMF.pure_bind] at ho
  simp only [ite_true,op,oq] at ho
  obtain ⟨k,hk,h⟩ := (PMF.mem_support_bind_iff ..).mp ho
  have len := BitString.length_of_mem_support_uniformList hk
  obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨sig,hsg,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  refine ⟨_,k,rfl,?_⟩
  simp only [accept,vq,PMF.pure_bind,ite_true,oq]
  rw [signature_check g.s g.S hs q.vk qsk _ sig ks (ms k len c hc) hsg,PMF.pure_bind]
  simp only [ite_true]
  trans (PKE.dec g.e g.E psk c).map (fun _ => some (q.id,k))
  swap
  · exact PMF.map_const _ _
  apply Probability.PMF.map_congr_on_support
  intro raw hraw
  rw [PKE.PublicComparison.decrypt_support g.e g.E he ke (me k len) hc hraw,decrypt_pair g k q.id len (me k len)]
  rfl

end Foundations.AKEOneFlows
