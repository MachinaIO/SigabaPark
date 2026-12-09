import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityBound

open SigabaNeo Foundations GenericThresholdSig GenericThresholdSig.SecurityTrace

theorem solution (K d : ℕ) (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (hm : b.msgLens = p.msgLens)
    (hsim : ∀ (A : Machine 2) (j : ℕ), j ∈ Finset.Icc 1 p.n → ∃ R : Machine 1,
      Simulates p b S (implementation p b S) (Signature.cost S) A j R ∧
        R.cost ≤ K * (simulationSize p b S + A.cost)^d) (hb : Signature.Secure b S) (margin : 2^p.secBits * p.n * K * (simulationSize p b S + 2^p.secBits)^d ≤ 2^b.secBits) :
    ThresholdSig.Secure p (implementation p b S) := by
  exact SecurityTrace.secure_of_simulators K d p b S _ _ (implementation_laws p b S hm) hsim hb margin
