import Definitions.Def_Foundations_NonceSealOpening

open SigabaNeo Foundations Foundations.NonceSealTape Foundations.NonceSealImpl

theorem Foundations.NonceSealOpening.wire_law (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (ke km w d iv : W) (he : ke.length = E.keyLen) :
    let p := params s E M ad
    AEAD.dec p (impl p E I M J) (ke++km) w d iv = NonceSealOpening.openLaw p E I M J ke km w d iv ∧
    ((¬ ∃ c t : W, w=encodeTuple [c,t]) → AEAD.dec p (impl p E I M J) (ke++km) w d iv = PMF.pure ([],[])) := by
  sorry
