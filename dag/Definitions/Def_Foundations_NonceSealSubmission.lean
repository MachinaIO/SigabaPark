import Definitions.Def_Foundations_NonceSealIntegrity
import Definitions.Def_Foundations_StreamCipher_Handler

namespace Foundations.NonceSealSubmission
open SigabaNeo AssociatedEtMForge NonceSealImpl NonceSealOpening

theorem reject_win (p : AEAD.Params) (A : Impl AEAD.sig) (key w d iv : W)
    (ts : List NonceMAC.Triple) (hd : AEAD.dec p A key w d iv = PMF.pure ([],[])) :
    AEAD.ciWin p A key ts (encodeTuple [w,d,iv]) = PMF.pure false := by
  have e : decodeArgs 3 (encodeTuple [w,d,iv]) = some [w,d,iv] := CPACipher.decodeArgs_encodeTuple [w,d,iv]
  unfold AEAD.ciWin
  simp only [e]
  split <;> simp [hd,AE.Accepts,PMF.pure_map]

theorem outside (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km c t d iv : W)
    (hm : ¬NonceMAC.IsMsg M (encodeTuple [c,d])) :
    openLaw p E I M J ke km (encodeTuple [c,t]) d iv = PMF.pure ([],[]) := by
  obtain ⟨hl,hr,hf⟩ := NonceOpenNormalize.honest c t
  change (encodeTuple [c,d]).length ∉ M.msgLens at hm
  unfold openLaw
  split
  · rw [hl,hr,hf,NonceOpenAdmission.flag,if_neg hm,NonceOpenDecrypt.rejected _ _ _ _ _ _ _ _ _ _ _ (by decide)]
    simp [NonceOpenVerdict.reject,PMF.pure_map,pairOut_pair]
  · rfl

theorem total_score (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen)
    (hn : E.nonceLen=M.nonceLen) (rs : List Entry) (o : W) (N : ℕ) (ho : o.length ≤ N) :
    let p := params s E M ad
    prob (AEAD.ciWin p (impl p E I M J) (ke++km) (rs.map cipher) o) (·=true) ≤
    prob (((AssociatedEtMForge.machine N).run o).bind
      (NonceMAC.forgeryWins M J km (rs.reverse.map signed))) (·=true) := by
  let p := params s E M ad
  change prob (AEAD.ciWin p (impl p E I M J) _ _ _) _ ≤ _
  have zero_le_score (u : W) : 0 ≤ prob (((AssociatedEtMForge.machine N).run u).bind
      (NonceMAC.forgeryWins M J km (rs.reverse.map signed))) (·=true) := ENNReal.toReal_nonneg
  by_cases h : ∃ w d iv : W, o=encodeTuple [w,d,iv]
  · obtain ⟨w,d,iv,rfl⟩ := h
    by_cases h' : ∃ c t : W, w=encodeTuple [c,t]
    · obtain ⟨c,t,rfl⟩ := h'
      let r : Entry := ⟨c,t,d,iv⟩
      by_cases hm : NonceMAC.IsMsg M (encodeTuple [c,d])
      · change prob (AEAD.ciWin p _ _ _ (word (cipher r))) _ ≤ prob (((AssociatedEtMForge.machine N).run
          (word (cipher r))).bind _) _
        simp [GGM.length_encodeTuple'] at ho
        rw [AssociatedEtMForge.law N r (by dsimp [r]; omega) (by dsimp [r]; omega)
          (by dsimp [r]; omega) (by dsimp [r]; omega),PMF.pure_bind]
        exact NonceSealIntegrity.score s E I M J ad ke km he hn rs r hm
      · have hd := (dec s E I M J ad ke km (encodeTuple [c,t]) d iv he).trans (outside p E I M J ke km c t d iv hm)
        rw [reject_win _ _ _ _ _ _ _ hd]
        simpa [prob,PMF.toOuterMeasure_pure_apply] using zero_le_score (encodeTuple [encodeTuple [c,t],d,iv])
    · have hd := (dec s E I M J ad ke km w d iv he).trans (malformed p E I M J ke km w d iv h')
      rw [reject_win _ _ _ _ _ _ _ hd]
      simpa [prob,PMF.toOuterMeasure_pure_apply] using zero_le_score (encodeTuple [w,d,iv])
  · have hz : AEAD.ciWin p (impl p E I M J) (ke++km) (rs.map cipher) o = PMF.pure false := by
      unfold AEAD.ciWin
      split
      next w d iv e => exact False.elim (h ⟨w,d,iv,(StreamCipher.Handler.decodeArgs_eq_some e).symm⟩)
      next => rfl
    rw [hz]
    simpa [prob,PMF.toOuterMeasure_pure_apply] using zero_le_score o

end Foundations.NonceSealSubmission
