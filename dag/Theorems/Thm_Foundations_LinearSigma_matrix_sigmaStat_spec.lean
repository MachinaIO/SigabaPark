import Definitions.Def_Foundations_LinearSigma_Uniform
import Definitions.Def_Foundations_LinearSigma_Matrix

open SigabaNeo Foundations Foundations.LinearSigma Foundations.LinearSigma.Generic

theorem Foundations.LinearSigma.matrix_sigmaStat_spec : ∃ C d : ℕ, ∀ (q m n t : ℕ) [Fact q.Prime] (G : Type)
    [AddCommGroup G] [Module (ZMod q) G] (ex : Vec q n ↪ Word) (ev : (Fin m → G) ↪ Word)
    (ey : Statement G m n ↪ Word) (desc : Word),
    let M := matrixModel ex ev ey desc
    ∀ (p : SigmaProtocol.Params) (K : Arithmetic M t p) (R : Registry),
    2^p.chalLen ≤ q → n*q*2^p.secBits ≤ 2^t →
    ∃ u : Submission (SigmaProtocolStat M.rel p) R,
      (∀ i, u.deps i = []) ∧ u.impl = implementation K ∧
      u.N ≤ C*(inputSize K+1)^d ∧ Spec (SigmaProtocolStat M.rel p) R u := by sorry
