import Definitions.Def_Foundations_EncryptedPrefixBound

open Foundations
open Cslib SigabaNeo PrefixFreePRF HashExtensionBlock HashExtensionPair
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound
open MeasureTheory
open Foundations.EncryptedPrefixBound

theorem solution {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : Params) (I : Impl PRF.sig) (msg : M ↪ Msg) (hm : ∀ m, admissible p (msg m))
    (hw : WellFormed p I) (hp : 0<p.blockLen) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (c : Codec M Y) (d : Codec (Digest p) Y) (A : Machine 1) (x : List Bool)
    (B L bits : ℕ) (enc : Encoder c d (inner p I msg) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Digest p → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Digest p → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (inner p I msg) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + (A.time.choose 2 : ℝ)*errorBound p := by
  exact Foundations.EncryptedPrefixBound.security p I msg hm hw hp hs he c d A x B L bits enc sz F prf
