import Definitions.Def_Foundations_Impl_PRGParallel_Sequential

open SigabaNeo Foundations

/-- Uniform sequential composition. One polynomial bounds implementation cost and
the hybrid reduction overhead for all parameter choices. For fixed remaining parameters and
base-machine cost the polynomial dependence on the base security level is eventually
dominated by its exponential security budget. -/
theorem Foundations.PRGSeq.sequential_secure_uniform :
    ∃ K D : ℕ, ∀ (p : PRG.Params) (m n t secBits' : ℕ),
      p.outLen = m + p.seedLen → n ≤ 2 ^ t → ∀ (g : Impl PRG.sig) (f : List Bool → List Bool),
      PRGPar.Computes p g f → PRG.WellFormed p g →
      ∃ impl : Impl PRG.sig, PRGSeq.IsSequential p m n secBits' f impl ∧
        PRG.cost impl ≤ K * (p.seedLen + p.outLen + p.secBits + m + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 ∧
        PRG.WellFormed (PRGSeq.seqParams p m n secBits') impl ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
            ((K * (p.seedLen + p.outLen + p.secBits + m + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (PRGSeq.seqParams p m n secBits') impl) := by
  sorry
