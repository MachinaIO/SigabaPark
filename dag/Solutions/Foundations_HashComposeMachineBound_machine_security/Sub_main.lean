import Definitions.Def_Foundations_HashComposeMachineBound

open Foundations
open Cslib SigabaNeo SigabaNeo.Tape HashComposeMachineView HashComposeMachineSwitch
open EncodedPRFForward (clean reduction factor)
open Foundations.HashComposeMachineBound

theorem solution {K M X Y : Type} [Fintype K] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y) (d : Codec X Y)
    (A : Machine 1) (x : W) (B L secBits : ℕ) (e : Encoder c d h A.time B)
    (size : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (X → Y))
    (prf : ∀ R : Machine 1, IndistBits secBits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (X → Y))))
    (ε : ℝ) (hn : 0 ≤ ε) (pair : ∀ a b, a≠b → prob μ (fun k => h k a = h k b) ≤ ε) :
    |win c A x (composeLaw μ h F) - win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
      Real.sqrt ((budget e L * A.cost : ℕ) / (2:ℝ)^secBits) + (A.time.choose 2 : ℝ)*ε := by
  exact Foundations.HashComposeMachineBound.security μ h c d A x B L secBits e size F prf ε hn pair
