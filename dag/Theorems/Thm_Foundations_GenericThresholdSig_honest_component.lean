import Definitions.Def_Foundations_Impl_GenericThresholdSig

open SigabaNeo Foundations Threshold GenericThresholdSig

theorem Foundations.GenericThresholdSig.honest_component (p : ThresholdSig.Params) (base : Signature.Params) (S : Impl Signature.sig)
    (bound : ℕ) (pk m w : Word) (L : Finset ℕ) (hL : IsIndexSet p.n (p.t-1) L)
    (hw : valid base S p.n p.t bound pk m w) :
    ∃ J ws, w = signature J ws ∧ ∃ j v, j ∈ J ∧ j ∉ L ∧
      (j,v) ∈ (J.sort (· ≤ ·)).zip ws ∧ ok base S (share p.n pk j) m v := by
  sorry
