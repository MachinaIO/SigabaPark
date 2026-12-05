import Definitions.Def_Foundations_Impl_PRGParallel_SequentialLoopMachines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (m n t secBits' : ℕ)
    (hL : p.outLen = m + p.seedLen) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        PRGSeq.IsSequential p m n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ 6 ∧
        PRG.WellFormed (PRGSeq.seqParams p m n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (PRGSeq.seqParams p m n secBits') g') :=
  PRGSeq.sequential_secure_loop_of_machines p m n t secBits' hL hn
