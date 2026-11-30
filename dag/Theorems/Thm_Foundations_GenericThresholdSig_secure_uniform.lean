import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityBound

open SigabaNeo Foundations GenericThresholdSig GenericThresholdSig.SecurityTrace

theorem Foundations.GenericThresholdSig.secure_uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig), b.msgLens = p.msgLens → Signature.Secure b S →
    2^p.secBits * p.n * K * (simulationSize p b S + 2^p.secBits)^d ≤ 2^b.secBits →
    ThresholdSig.Secure p (implementation p b S) := by
  sorry
