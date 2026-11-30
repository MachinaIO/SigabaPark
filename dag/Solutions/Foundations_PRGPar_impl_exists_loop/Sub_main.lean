import Definitions.Def_Foundations_Impl_PRGParallel_LoopMachines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (n secBits' : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ g' : Impl PRG.sig, PRGPar.IsParallel p n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ 6 :=
  PRGPar.impl_exists_loop_of_machines p n secBits'
