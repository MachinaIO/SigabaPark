import Definitions.Def_Foundations_NonceSealImpl
import Definitions.Def_Foundations_AssociatedEtMPrivacy

namespace Foundations.NonceSealPrivacy
open SigabaNeo NonceSealTape NonceSealImpl

theorem same (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (b : Bool)
    (he : ke.length = E.keyLen) (hk : km.length = M.keyLen) :
    let p := params s E M ad
    AssociatedEtMPrivacy.router p M J km (NonceCipher.ncpaOracle E I b ke) =
      AEAD.cpaOracle p (impl p E I M J) b (ke++km) := by
  let p := params s E M ad
  funext q used
  unfold AssociatedEtMPrivacy.router AEAD.cpaOracle
  split
  next l r d N h =>
    split
    next hg =>
      obtain ⟨hl,hr,hlen,hd,hN,hf⟩ := hg
      have ha : NonceCipher.IsMsg E l := hl
      have hb : NonceCipher.IsMsg E r := hr
      have hi : N.length = E.nonceLen := hN
      have eq : decodeArgs 3 (encodeTuple [l,r,N]) = some [l,r,N] := CPACipher.decodeArgs_encodeTuple [l,r,N]
      cases b <;> simp [h,NonceCipher.ncpaOracle,eq,hl,hr,hlen,hd,hN,hf,hi,ha,hb,show (params s E M ad).nonceLen = E.nonceLen from rfl,
        enc s E I M J ad ke km l d N he hk ha hd hi,enc s E I M J ad ke km r d N he hk hb hd hi,
        AssociatedEtMHost.encrypt,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    next hg => simp [h,hg]
  next h =>
    split
    next l r d N heq => exact (h l r d N heq).elim
    next => rfl

theorem averaged (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (b : Bool) (A : Machine 1) :
    let p := params s E M ad
    AEAD.cpaExp p (impl p E I M J) b A =
      (uniformWord E.keyLen).bind fun ke => (uniformWord M.keyLen).bind fun km =>
        A.runWith (AssociatedEtMPrivacy.router p M J km (NonceCipher.ncpaOracle E I b ke)) (AEAD.paramsWord p) [] := by
  dsimp only
  rw [AEAD.cpaExp,show uniformWord (params s E M ad).keyLen = _ from Cslib.BitString.uniformList_add E.keyLen M.keyLen,
    PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro ke he
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro km hk
  rw [same s E I M J ad ke km b (Cslib.BitString.length_of_mem_support_uniformList he)
    (Cslib.BitString.length_of_mem_support_uniformList hk)]
  rfl

end Foundations.NonceSealPrivacy
