import Definitions.Def_Foundations_CommonSuffixMixture

open Foundations
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock CommonSuffixBound
open HashExtensionPair (admissible extendable value)
open Foundations.CommonSuffixMixture

theorem solution {M : Type} [Fintype M] [DecidableEq M] (p : Params) (I : Impl PRF.sig)
    (hw : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i)) (L Q : ℕ) (hl : ∀ i, (msg i).length ≤ L)
    (space : L*Q < 2^p.blockLen) (D : PMF (Batch M Q)) :
    prob (D.bind (fun b => (uniformWord p.keyLen).map fun k => decide
      (¬Function.Injective (value p I k ∘ (b.2.trans msg))))) (·=true) ≤ error p msg Q := by
  exact Foundations.CommonSuffixMixture.mixed p I hw hs he msg hm L Q hl space D
