import Definitions.Def_Foundations_CommonSuffixBound

open Foundations
open SigabaNeo Cslib EncodedPRF HashExtensionPair HashExtensionBlock CommonSuffixTest PrefixFreePRF
open Foundations.CommonSuffixBound

theorem solution (p : Params) (I : Impl PRF.sig) (he : extendable p I)
    {Q L : ℕ} (m : Fin Q ↪ Msg) (hm : ∀ i, admissible p (m i))
    (hl : ∀ i, (m i).length ≤ L) (space : L*Q < 2^p.blockLen) :
    (∀ i, IsInput p (queries p m i)) ∧ Function.Injective (queries p m) ∧
    (∀ i j, ¬ ProperPrefix (queries p m i) (queries p m j)) ∧
    (∀ g, (transcript g (wrapper p m)).2.length = Q) ∧
    original p I m ≤ |real p I m - independent p.outLen Q| + (Q.choose 2 : ℝ)/2^p.outLen := by
  exact Foundations.CommonSuffixBound.sharp p I he m hm hl space
