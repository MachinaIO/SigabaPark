import Definitions.Def_Foundations_Impl_PRGParallel_LoopMachines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (n t secBits' : ℕ) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        PRGPar.IsParallel p n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ 6 ∧
        PRG.WellFormed (PRGPar.parParams p n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (PRGPar.parParams p n secBits') g') :=
  PRGPar.parallel_secure_loop_of_machines p n t secBits' hn
