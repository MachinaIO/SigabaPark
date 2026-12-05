import Definitions.Def_Foundations_NonceSealOpening
import Definitions.Def_Foundations_NonceSealCost

namespace Foundations.NonceSealCorrect
open SigabaNeo NonceSealTape NonceSealImpl NonceSealOpening

def AuthDomain (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (ad : Finset ℕ) :=
  ∀ ke m d iv : W, ke.length = E.keyLen → NonceCipher.IsMsg E m → d.length ∈ ad → iv.length = E.nonceLen →
    ∀ c ∈ (NonceCipher.enc E I ke m iv).support, NonceMAC.IsMsg M (encodeTuple [c,d])

theorem cap (s : ℕ) (E : NonceCipher.Params) (M : NonceMAC.Params) (ad : Finset ℕ)
    (ke km c t d iv : W) (C T : ℕ) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (hc : c.length ≤ C) (ht : t.length ≤ T) (hd : d.length ∈ ad) (hi : iv.length=E.nonceLen) :
    let p := params s E M ad
    (encodeTuple [AEAD.paramsWord p,ke++km,encodeTuple [c,t],d,iv]).length ≤ packetCap p C T := by
  have h := Finset.le_sup (f:=id) hd
  change d.length ≤ ad.sup id at h
  simp [packetCap,params,GGM.length_encodeTuple',he,hk,hi]; omega

theorem of_laws (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ad : Finset ℕ) (hn : E.nonceLen=M.nonceLen) (domain : AuthDomain E I M ad)
    (hE : NonceCipher.Correct E I) (hM : NonceMAC.Correct M J) (A : Impl AEAD.sig)
    (hen : ∀ ke km m d iv : W, ke.length=E.keyLen → km.length=M.keyLen → NonceCipher.IsMsg E m →
      d.length ∈ ad → iv.length=E.nonceLen → AEAD.enc (params s E M ad) A (ke++km) m d iv =
        AssociatedEtMHost.encrypt E I M J ke km m d iv)
    (hde : ∀ ke km w d iv : W, ke.length=E.keyLen → AEAD.dec (params s E M ad) A (ke++km) w d iv =
      openLaw (params s E M ad) E I M J ke km w d iv) :
    AEAD.Correct (params s E M ad) A := by
  intro key m d iv hk hm hd hi
  let ke := key.take E.keyLen
  let km := key.drop E.keyLen
  change key.length = E.keyLen+M.keyLen at hk
  have hke : ke.length = E.keyLen := by simp [ke,hk]
  have hkm : km.length = M.keyLen := by simp [km,hk]
  change NonceCipher.IsMsg E m at hm
  change d.length ∈ ad at hd
  change iv.length=E.nonceLen at hi
  have key_eq : key = ke++km := (List.take_append_drop ..).symm
  unfold AEAD.decryptLaw
  rw [key_eq,hen ke km m d iv hke hkm hm hd hi]
  apply EtM.apply_eq_one_of_support
  intro z hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨w,hw,hz⟩ := hz
  unfold AssociatedEtMHost.encrypt at hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨c,hc,hw⟩ := hw
  rw [PMF.mem_support_map_iff] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  have hcap := cap s E M ad ke km c t d iv _ _ hke hkm
    (ElGamalR.length_out1_le I NonceCipher.Alg.enc _ _ c hc)
    (ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t ht) hd hi
  rw [hde ke km _ d iv hke,canonical _ E I M J _ _ c t d iv (domain ke m d iv hke hm hd hi c hc) hcap] at hz
  unfold AssociatedEtMScore.decrypt at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨ok,hok,hz⟩ := hz
  have yes : ok = true := EtM.eq_of_apply_eq_one
    (hM km (encodeTuple [c,d]) iv hkm (domain ke m d iv hke hm hd hi c hc) (hi.trans hn)) ok
    ((PMF.mem_support_bind_iff ..).mpr ⟨t,ht,hok⟩)
  subst ok
  simp only [if_true,PMF.mem_support_map_iff] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  have eq := EtM.eq_of_apply_eq_one (hE ke m iv hke hm hi) a ((PMF.mem_support_bind_iff ..).mpr ⟨c,hc,ha⟩)
  rw [eq]

theorem correct (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ad : Finset ℕ) (hn : E.nonceLen=M.nonceLen) (domain : AuthDomain E I M ad)
    (hE : NonceCipher.Correct E I) (hM : NonceMAC.Correct M J) :
    let p := params s E M ad
    AEAD.Correct p (impl p E I M J) := by
  exact of_laws s E I M J ad hn domain hE hM _ (enc s E I M J ad) (dec s E I M J ad)

end Foundations.NonceSealCorrect
