import Definitions.Def_Foundations_CommittedCompiledTest

namespace Foundations.CommittedCompiledTest
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic CommittedCircuit CommittedCircuitVector
open ConversationNativeBound Turing.MultiTapeTM
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q) (μ : PMF (First q n m V C S))
  (D : S → Transcript q n m G V → PMF Bool)

variable {g ι μ D} {t : ℕ} (P : Ports g ι μ D t)

theorem _root_.solution (hg : Function.Bijective (fun s : ZMod q => s • g)) (δ : ℝ)
    (h : ∀ i,|(game (components P) (CommittedNativeReduction.bases (q:=q) g) (realPair (q:=q) g) i true).toReal -
      (game (components P) (CommittedNativeReduction.bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    |(adaptive g ι μ D false true).toReal-(adaptive g ι μ D true true).toReal| ≤
      m*(δ+2*((2*(m-1)+CommittedTerminal.count n m:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))) := by
  exact security P hg δ h

end Foundations.CommittedCompiledTest
