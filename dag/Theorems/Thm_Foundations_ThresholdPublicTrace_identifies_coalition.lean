import Definitions.Def_Foundations_ThresholdPublicTrace

open Foundations SigabaNeo Cslib Threshold ThresholdSigVariants Foundations.ThresholdPublicTrace
open scoped ENNReal

theorem Foundations.ThresholdPublicTrace.identifies_coalition (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (ht : traceCorrect T p f) (m : Word) (hm : ThresholdSig.IsMsg p m) (J K : Finset ℕ)
    (hj : IsIndexSet p.n p.t J) (hk : IsIndexSet p.n p.t K) (hne : J≠K) :
    ((ThresholdSig.keyGen p f).bind fun k => probe J K (signTogether p f k m) (traced T k.1 m))=PMF.pure true := by
  sorry
