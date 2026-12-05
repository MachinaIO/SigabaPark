import Definitions.Def_Foundations_EncryptedPrefixSharp

open Foundations
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock HashExtensionPair CommonSuffixMixture
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound EncryptedPrefixBound
open Foundations.EncryptedPrefixSharp

theorem solution {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : Params) (I : Impl PRF.sig) (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i))
    (hw : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (c : Codec M Y) (d : Codec (Digest p) Y) (A : Machine 1) (x : List Bool)
    (ℓ B L bits : ℕ) (hl : ∀ i,(msg i).length ≤ ℓ) (space : ℓ*A.time < 2^p.blockLen)
    (enc : Encoder c d (inner p I msg) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Digest p → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Digest p → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (inner p I msg) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + error p msg A.time := by
  exact Foundations.EncryptedPrefixSharp.security p I msg hm hw hs he c d A x ℓ B L bits hl space enc sz F prf
