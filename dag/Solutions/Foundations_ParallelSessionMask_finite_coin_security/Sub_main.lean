import Definitions.Def_Foundations_ParallelSessionMask

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib NumberKit EncodedPRF ParallelMACGame
open scoped ENNReal
open Foundations.ParallelSessionMask

theorem solution {p L : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (t : ℕ) (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) (G : PMF (Y → Y))
    (a : Tree (Msg p L) Y) (Q : ℕ) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype (Y → Y)
    let R := Probability.PMF.uniformOfFintype (Msg p L → Y)
    let w := fun G' F' => prob (run G' (masked i F') a) (·=true)
    |prob (sample t (session i F G a)) (·=true) - prob (R.map fun f => (transcript f a).1) (·=true)| ≤
      (p:ℝ)/2^t + (|w G F - w V F| + |w V F - w V U| + ((Q*L).choose 2 : ℝ)/p +
        (Q.choose 2 : ℝ)/Fintype.card Y) := by
  exact Foundations.ParallelSessionMask.security t i F G a Q limit
