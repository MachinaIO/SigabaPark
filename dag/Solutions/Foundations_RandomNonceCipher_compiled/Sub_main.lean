import Definitions.Def_Foundations_RandomNonceCipher

open Foundations SigabaNeo Cslib Foundations.RandomNonceCipher

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params)
    (I : Impl PRF.sig) (J : Impl Cipher.sig) (hf : PRF.WellFormed F I) (hlen : F.outLen=E.keyLen)
    (hc : Cipher.Correct E J) :
    Cipher.cost (impl s F E I J) ≤ budget s F E I J ∧ Cipher.Correct (params s F E) (impl s F E I J) ∧
    ∀ (k m : List Bool), k.length=F.keyLen → Cipher.IsMsg E m →
      Cipher.enc (params s F E) (impl s F E I J) k m = (uniformWord F.inLen).bind fun z =>
        (Cipher.enc E J (NonceDerivedCipher.key F I k z) m).map fun c => encodeTuple [z,c] := by
  exact ⟨cost ..,correct _ _ _ _ _ hf hlen hc,enc _ _ _ _ _ hf⟩
