import Definitions.Def_Foundations_AssociatedEtMScore

namespace Foundations.AssociatedEtMHost
open SigabaNeo AssociatedEtMForge

noncomputable def encrypt (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km m d N : W) : PMF W :=
  (NonceCipher.enc E I ke m N).bind fun c =>
    (NonceMAC.sign M J km (encodeTuple [c,d]) N).map fun t => encodeTuple [c,t]

noncomputable def localCI (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km : W) :
    Fin 1 × W → StateT (List Entry) PMF W := fun q rs =>
  match decodeArgs 3 q.2 with
  | some [m,d,N] =>
    if AEAD.IsMsg p m ∧ AEAD.IsAD p d ∧ N.length = p.nonceLen ∧ N ∉ rs.map Entry.nonce then
      (NonceCipher.enc E I ke m N).bind fun c =>
        (NonceMAC.sign M J km (encodeTuple [c,d]) N).map fun t =>
          (encodeTuple [c,t],⟨c,t,d,N⟩ :: rs)
    else PMF.pure ([],rs)
  | _ => PMF.pure ([],rs)

theorem projects (p : AEAD.Params) (A : Impl AEAD.sig) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (k ke km : W)
    (he : ∀ m d N, AEAD.enc p A k m d N = encrypt E I M J ke km m d N)
    (q : Fin 1 × W) (rs : List Entry) :
    ((localCI p E I M J ke km q rs).map fun z => (z.1,z.2.map cipher)) =
      AEAD.ciOracle p A k q (rs.map cipher) := by
  unfold localCI AEAD.ciOracle
  split <;> simp [*,List.map_map,Function.comp_def,cipher,encrypt,PMF.map_bind,PMF.map_comp,
    he,PMF.pure_map] <;> split <;> simp [*,PMF.pure_map,PMF.map_bind,PMF.map_comp,
      Function.comp_def,cipher,he,encrypt]

theorem host (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km m d N : W) (rs : List Entry)
    (hm : AEAD.IsMsg p m) (hd : AEAD.IsAD p d) (hn : N.length = p.nonceLen)
    (hn' : N.length = M.nonceLen) (hf : N ∉ rs.map Entry.nonce)
    (had : ∀ c ∈ (NonceCipher.enc E I ke m N).support, NonceMAC.IsMsg M (encodeTuple [c,d])) :
    ((localCI p E I M J ke km (0,encodeTuple [m,d,N]) rs).map
      (fun z => (z.1,z.2.reverse.map signed))) =
    ((NonceCipher.enc E I ke m N).bind fun c =>
      (NonceMAC.signOracle M J km (0,encodeTuple [encodeTuple [c,d],N]) (rs.reverse.map signed)).map
        fun z => (encodeTuple [c,z.1],z.2)) := by
  have e : decodeArgs 3 (encodeTuple [m,d,N]) = some [m,d,N] := CPACipher.decodeArgs_encodeTuple [m,d,N]
  unfold localCI
  simp only [e,hm,hd,hn,hf,not_false_eq_true,true_and,if_true,PMF.map_bind,PMF.map_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro c hc
  have e' : decodeArgs 2 (encodeTuple [encodeTuple [c,d],N]) = some [encodeTuple [c,d],N] :=
    CPACipher.decodeArgs_encodeTuple [encodeTuple [c,d],N]
  simp [NonceMAC.signOracle,e',had c hc,NonceMAC.IsNonce,hn',signed,List.map_map,
    Function.comp_def,hf,PMF.map_comp,List.map_reverse]

end Foundations.AssociatedEtMHost
