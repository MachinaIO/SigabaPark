import Definitions.Def_Foundations_ParallelSampledPorts

open SigabaNeo Cslib Foundations Foundations.ParallelPortTape Foundations.ParallelSampledPorts Foundations.FeistelHybridRounds

theorem solution (w p t n L : ℕ) (A : Machine 1) (x input : List Bool) (f : Fin 3 → List Bool → List Bool) :
    (ParallelSampledPorts.machine w p t n L A x).cost ≤ factor w p t n L (Fetch.fetch A).time x*(111*A.cost) ∧
    (ParallelSampledPorts.machine w p t n L A x).runWith (oracle f) input ()= (uniformWord t).bind
      fun k => A.runWith (ParallelRuntimeVector.host (answer w p n L f k)) x () := by
  exact ⟨ParallelSampledPorts.cost ..,ParallelSampledPorts.run ..⟩
