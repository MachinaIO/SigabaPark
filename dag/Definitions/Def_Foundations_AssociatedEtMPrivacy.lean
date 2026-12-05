import Definitions.Def_Foundations_AssociatedEtMHost

namespace Foundations.AssociatedEtMPrivacy
open SigabaNeo AssociatedEtMForge

noncomputable def router (p : AEAD.Params) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (km : W) (host : Fin 1 × W → StateT (List W) PMF W) :
    Fin 1 × W → StateT (List W) PMF W := fun q used =>
  match decodeArgs 4 q.2 with
  | some [l,r,d,N] =>
    if AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length = r.length ∧ AEAD.IsAD p d ∧ N.length = p.nonceLen ∧ N ∉ used then
      (host (0,encodeTuple [l,r,N]) used).bind fun z =>
        (NonceMAC.sign M J km (encodeTuple [z.1,d]) N).map fun t => (encodeTuple [z.1,t],z.2)
    else PMF.pure ([],used)
  | _ => PMF.pure ([],used)

theorem same (p : AEAD.Params) (A : Impl AEAD.sig) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (k ke km : W) (b : Bool)
    (hm : E.msgLens = p.msgLens) (hn : E.nonceLen = p.nonceLen)
    (he : ∀ m d N, AEAD.enc p A k m d N = AssociatedEtMHost.encrypt E I M J ke km m d N) :
    router p M J km (NonceCipher.ncpaOracle E I b ke) = AEAD.cpaOracle p A b k := by
  funext q used
  unfold router AEAD.cpaOracle
  split
  next l r d N h =>
    split
    next hg =>
      obtain ⟨hl,hr,hlen,hd,hN,hf⟩ := hg
      have ha : NonceCipher.IsMsg E l := by simpa [NonceCipher.IsMsg,AEAD.IsMsg,hm] using hl
      have hb : NonceCipher.IsMsg E r := by simpa [NonceCipher.IsMsg,AEAD.IsMsg,hm] using hr
      have eq : decodeArgs 3 (encodeTuple [l,r,N]) = some [l,r,N] := CPACipher.decodeArgs_encodeTuple [l,r,N]
      simp [h,NonceCipher.ncpaOracle,eq,hl,hr,hlen,hd,hN,hf,hn,ha,hb,he,AssociatedEtMHost.encrypt,
        PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    next hg => simp [h,hg]
  next h =>
    split
    next l r d N heq => exact (h l r d N heq).elim
    next => rfl

end Foundations.AssociatedEtMPrivacy
