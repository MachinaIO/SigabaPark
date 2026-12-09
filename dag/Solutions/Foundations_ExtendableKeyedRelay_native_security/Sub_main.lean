import Definitions.Def_Foundations_ExtendableKeyedRelay

open Foundations
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock HashExtensionPair EncryptedPrefixBound
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose
open WordHashEncoder (Domain source target)
open CBCKeyedBlocks (lengths)
open Foundations.ExtendableKeyedRelay

theorem solution {Y : Type} [Fintype Y] [Nonempty Y] (p : Params) (I : Impl PRF.sig) (L : ℕ)
    (hn : 0<p.blockLen) (lt : L<p.maxBlocks) (hw : WellFormed p I) (hs : PrefixFreeSecure p I)
    (he : extendable p I) (out : Y ↪ List Bool) (A : Machine 1) (x : List Bool) (N bits : ℕ) (sz : ∀ y,(out y).length ≤ N)
    (space : L*A.time < 2^p.blockLen) (F : PMF (Relay.WordLe p.outLen → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target p.outLen out) R x F)
      (win (target p.outLen out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe p.outLen → Y)))) :
    let C := source (lengths p.blockLen L) out
    let μ := Probability.PMF.uniformOfFintype (Key p)
    |win C A x (composeLaw μ (family p I L hn) F) - win C A x (Probability.PMF.uniformOfFintype (Domain (lengths p.blockLen L) → Y))| ≤
      Real.sqrt ((budget (encoder p I L A.time hn lt hw out) N * A.cost : ℕ)/(2:ℝ)^bits) +
      CommonSuffixMixture.error p (msg p L hn) A.time := by
  exact Foundations.ExtendableKeyedRelay.security p I L hn lt hw hs he out A x N bits sz space F prf
