import Definitions.Def_Foundations_NonceSealCorrect

namespace Foundations.NonceSealIntegrity
open SigabaNeo NonceSealImpl AssociatedEtMForge AssociatedEtMHost NonceSealOpening

theorem projection (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (q : Fin 1 × W) (rs : List Entry) :
    let p := params s E M ad
    ((localCI p E I M J ke km q rs).map fun z => (z.1,z.2.map cipher)) =
      AEAD.ciOracle p (impl p E I M J) (ke++km) q (rs.map cipher) := by
  dsimp only
  unfold localCI AEAD.ciOracle
  split
  next m d N h =>
    simp only [h,List.map_map,Function.comp_def,cipher]
    split
    next hg =>
      obtain ⟨hm,hd,hi,hf⟩ := hg
      simp [hm,hd,hi,hf,enc s E I M J ad ke km m d N he hk hm hd hi,encrypt,
        PMF.map_comp,PMF.map_bind,Function.comp_def,cipher]
    next hg => simp [hg,PMF.pure_map]
  next h =>
    rw [PMF.pure_map]
    split
    next m d N hh => exact (h m d N hh).elim
    next => rfl

theorem history (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (A : Machine 1) :
    let p := params s E M ad
    (A.runWith (localCI p E I M J ke km) (AEAD.paramsWord p) []).map (fun z => (z.1,z.2.map cipher)) =
      A.runWith (AEAD.ciOracle p (impl p E I M J) (ke++km)) (AEAD.paramsWord p) [] := by
  dsimp only
  symm
  exact Relay.runWith_stateMap _ _ (List.map cipher) (fun q rs => (projection s E I M J ad ke km he hk q rs).symm) _ []

theorem score (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen)
    (hn : E.nonceLen=M.nonceLen) (rs : List Entry) (r : Entry) (hm : NonceMAC.IsMsg M (signed r).1) :
    let p := params s E M ad
    prob (AEAD.ciWin p (impl p E I M J) (ke++km) (rs.map cipher) (word (cipher r))) (·=true) ≤
      prob (NonceMAC.forgeryWins M J km (rs.reverse.map signed) (word (signed r))) (·=true) := by
  let p := params s E M ad
  change prob (AEAD.ciWin p _ _ _ _) _ ≤ _
  by_cases h : (encodeTuple [AEAD.paramsWord p,ke++km,encodeTuple [r.c,r.t],r.d,r.nonce]).length ≤
      packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time
  · apply AssociatedEtMScore.score p _ E I M J _ ke km r rs hn hm
    rw [cipher,dec s E I M J ad ke km _ r.d r.nonce he]
    exact canonical p E I M J ke km r.c r.t r.d r.nonce hm h
  · have hc : decodeArgs 3 (word (cipher r)) = some [(cipher r).1,r.d,r.nonce] :=
      CPACipher.decodeArgs_encodeTuple [(cipher r).1,r.d,r.nonce]
    have hd : AEAD.dec p (impl p E I M J) (ke++km) (cipher r).1 r.d r.nonce = PMF.pure ([],[]) := by
      rw [cipher,dec s E I M J ad ke km _ r.d r.nonce he,openLaw,if_neg h]
    unfold AEAD.ciWin
    simp only [hc]
    split <;> try rw [hd]
    all_goals simp [PMF.pure_map,AE.Accepts,prob,PMF.toOuterMeasure_pure_apply,ENNReal.toReal_nonneg]

end Foundations.NonceSealIntegrity
