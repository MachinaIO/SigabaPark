import Definitions.Def_Foundations_LinearSigma_Uniform

open SigabaNeo Foundations Foundations.LinearSigma Foundations.LinearSigma.Generic

theorem Foundations.LinearSigma.sigmaStat_spec : ∃ C d : ℕ, ∀ (q n t : ℕ) [Fact q.Prime] (V Y : Type)
    [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y] (M : Model q (Vec q n) V Y)
    (p : SigmaProtocol.Params) (K : Arithmetic M t p) (R : Registry),
    2^p.chalLen ≤ q → n*q*2^p.secBits ≤ 2^t →
    ∃ u : Submission (SigmaProtocolStat M.rel p) R,
      (∀ i, u.deps i = []) ∧ u.impl = implementation K ∧
      u.N ≤ C*(inputSize K+1)^d ∧ Spec (SigmaProtocolStat M.rel p) R u := by sorry
