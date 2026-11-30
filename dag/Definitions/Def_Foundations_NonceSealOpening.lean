import Definitions.Def_Foundations_NonceSealImpl

namespace Foundations.NonceSealOpening
open SigabaNeo NonceSealTape NonceSealImpl

noncomputable def pairOut (w : W) : W × W :=
  let out := decodeTuple 2 w
  (out.getD 0 [],out.getD 1 [])
theorem pairOut_pair (l r : W) : pairOut (encodeTuple [l,r]) = (l,r) := by
  unfold pairOut; rw [show decodeTuple 2 (encodeTuple [l,r]) = [l,r] from decodeTuple_encodeTuple [l,r]]; rfl

noncomputable def openLaw (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km w d iv : W) : PMF (W × W) :=
  if (encodeTuple [AEAD.paramsWord p,ke++km,w,d,iv]).length ≤
      packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time then
    (NonceOpenDecrypt.decision E I M J ke km (NonceOpenNormalize.left w) (NonceOpenNormalize.right w)
      d iv (NonceOpenAdmission.flag M.msgLens (NonceOpenNormalize.left w) d (NonceOpenNormalize.tag w))).map pairOut
  else PMF.pure ([],[])

theorem dec (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ad : Finset ℕ) (ke km w d iv : W) (he : ke.length=E.keyLen) :
    let p := params s E M ad
    AEAD.dec p (impl p E I M J) (ke++km) w d iv = openLaw p E I M J ke km w d iv := by
  let p := params s E M ad
  let B := packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time
  change AEAD.dec p _ _ _ _ _ = _
  unfold AEAD.dec out2 Impl.run
  rw [machine_dec]
  change (((NonceOpenDecrypt.machine B (limit p E M I J) E I M J).run
    (encodeTuple [AEAD.paramsWord p,ke++km,w,d,iv])).map (decodeTuple 2)).map _ = _
  rw [PMF.map_comp,NonceOpenDecrypt.law _ _ _ _ _ _ _ _ _ _ _ _ he]
  · unfold openLaw
    split <;> first | rfl | rw [PMF.pure_map]; exact congrArg PMF.pure (pairOut_pair [] [])
  all_goals simp only [B,limit] <;> simp only [NonceCipher.cost,NonceMAC.cost] <;> omega

theorem canonical (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km c t d iv : W)
    (hm : NonceMAC.IsMsg M (encodeTuple [c,d]))
    (h : (encodeTuple [AEAD.paramsWord p,ke++km,encodeTuple [c,t],d,iv]).length ≤
      packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time) :
    openLaw p E I M J ke km (encodeTuple [c,t]) d iv =
      AssociatedEtMScore.decrypt E I M J ke km ⟨c,t,d,iv⟩ := by
  change (encodeTuple [c,d]).length ∈ M.msgLens at hm
  obtain ⟨hl,hr,hf⟩ := NonceOpenNormalize.honest c t
  rw [openLaw,if_pos h,hl,hr,hf,NonceOpenAdmission.flag,if_pos hm,NonceOpenDecrypt.decision,PMF.map_bind]
  unfold AssociatedEtMScore.decrypt NonceMAC.accepts
  rw [PMF.bind_map]
  congr 1
  funext v
  by_cases hv : v=[true] <;> simp [hv,MAC.Accepts,Function.comp_def,PMF.map_comp,pairOut_pair,
    NonceOpenVerdict.reject,PMF.pure_map]

theorem malformed (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km w d iv : W) (h : ¬∃ c t : W, w=encodeTuple [c,t]) :
    openLaw p E I M J ke km w d iv = PMF.pure ([],[]) := by
  unfold openLaw
  split
  · rw [NonceOpenNormalize.invalid w h,show NonceOpenAdmission.flag M.msgLens (NonceOpenNormalize.left w) d [false] = [false] by simp [NonceOpenAdmission.flag],NonceOpenDecrypt.rejected _ _ _ _ _ _ _ _ _ _ _ (by decide)]
    simp [NonceOpenVerdict.reject,PMF.pure_map,pairOut_pair]
  · rfl

end Foundations.NonceSealOpening
