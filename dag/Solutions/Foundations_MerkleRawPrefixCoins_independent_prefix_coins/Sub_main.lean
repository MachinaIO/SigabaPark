import Definitions.Def_Foundations_MerkleRawPrefixCoins

open Foundations Foundations.MerkleRawPrefixCoins SigabaNeo Cslib Cslib.Probability.PMF

theorem solution {I : Type} [Fintype I] [DecidableEq I] (D l : ℕ) (prefixWord : I → W)
    (width : ∀ i,(prefixWord i).length≤D) (unique : Function.Injective prefixWord) :
    (uniformOfFintype (PRF.Funs (D+1) l)).map (fun t i => t (address D (prefixWord i)))=
      uniformOfFintype (I → Fin l → Bool) := by
  exact Foundations.MerkleRawPrefixCoins.uniform D l prefixWord width unique
