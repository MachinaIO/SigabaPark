import Definitions.Def_Foundations_ThresholdAdaptivePrecision

open Foundations Foundations.ThresholdAdaptivePrecision SigabaNeo Cslib Probability
open scoped ENNReal

theorem solution {ops : ℕ} {σ : Type} {q : ℕ} [Fact q.Prime] (A : Machine ops) (b k : ℕ)
    (localStep : Fin ops × Word → σ → (Fin k → ZMod q) → PMF (Word × σ))
    (forward : Oracle ops σ) (localPort : Fin ops → Bool) (w : Word) (s : σ) :
    let O (u : PMF (Fin k → ZMod q)) : Oracle ops σ := fun x t =>
      if localPort x.1 then u.bind (localStep x t) else forward x t
    CloseTo (A.runWith (O (LinearSigma.draws q b k)) w s)
      (A.runWith (O (Cslib.Probability.PMF.uniformOfFintype _)) w s)
      (A.time*((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b))) := by
  exact ThresholdAdaptivePrecision.sampled A b k localStep forward localPort w s
