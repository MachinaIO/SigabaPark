import Definitions.Def_Foundations_CommonSuffixSecurity

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib PrefixFreePRF HashExtensionBlock CommonSuffixBound
open HashExtensionPair (admissible extendable value)
open CommonSuffixMachine (probe draws)
open CommonSuffixExperiments (accept birthday real_draws)
open Foundations.CommonSuffixSecurity

theorem solution (p : Params) (I : Impl PRF.sig) (hw : WellFormed p I) (hs : PrefixFreeSecure p I)
    (he : extendable p I) {Q L : ℕ} (m : Fin Q ↪ Msg) (hm : ∀ i, admissible p (m i))
    (hl : ∀ i, (m i).length ≤ L) (space : L*Q < 2^p.blockLen) :
    let ms := List.ofFn (queries p m)
    original p I m ≤ Real.sqrt ((budget p ms : ℝ)/2^p.secBits) + (Q.choose 2 : ℝ)/2^p.outLen := by
  exact Foundations.CommonSuffixSecurity.result p I hw hs he m hm hl space
