import Definitions.Def_Foundations_NonceSealOpening

open SigabaNeo Foundations Foundations.NonceSealTape Foundations.NonceSealImpl

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (ke km w d iv : W) (he : ke.length = E.keyLen) :
    let p := params s E M ad
    AEAD.dec p (impl p E I M J) (ke++km) w d iv = NonceSealOpening.openLaw p E I M J ke km w d iv ∧
    ((¬ ∃ c t : W, w=encodeTuple [c,t]) → AEAD.dec p (impl p E I M J) (ke++km) w d iv = PMF.pure ([],[])) := by
  dsimp only
  rw [NonceSealOpening.dec s E I M J ad ke km w d iv he]
  exact ⟨rfl,fun h => NonceSealOpening.malformed _ E I M J ke km w d iv h⟩
