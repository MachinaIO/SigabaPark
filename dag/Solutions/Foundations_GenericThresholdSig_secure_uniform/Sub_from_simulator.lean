import Theorems.Thm_Foundations_GenericThresholdSig_simulator_exists_uniform


open SigabaNeo Foundations GenericThresholdSig GenericThresholdSig.SecurityTrace

theorem solution : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig), b.msgLens = p.msgLens → Signature.Secure b S →
    2^p.secBits * p.n * K * (simulationSize p b S + 2^p.secBits)^d ≤ 2^b.secBits →
    ThresholdSig.Secure p (implementation p b S) := by
  obtain ⟨K,d,h⟩ := GenericThresholdSig.simulator_exists_uniform
  refine ⟨K,d,?_⟩
  intro p b S lens hs margin
  exact SecurityTrace.secure_of_simulators K d p b S _ _ (implementation_laws p b S lens)
    (h p b S lens) hs margin
