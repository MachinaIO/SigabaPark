import Definitions.Def_Foundations_ParallelMACGame

open Foundations
open SigabaNeo Cslib EncodedPRF HashComposeTrace HashIndexedXor ParallelMaskPrime
open Foundations.ParallelMACGame

theorem solution {p L : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) (G : PMF (Y → Y))
    (a : Tree (Msg p L) Y) (Q : ℕ) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype (Y → Y)
    let R := Probability.PMF.uniformOfFintype (Msg p L → Y)
    let w := fun G' F' => prob (run G' (masked i F') a) (·=true)
    (∀ g f, (transcript f (expand g a)).2.length ≤ Q*L) ∧
    (∀ (f : Idx p L → Y) (g : Y → Y), (transcript g (forward (hash f) a)).2.length ≤ Q) ∧
    |w G F - prob (R.map fun f => (transcript f a).1) (·=true)| ≤
      |w G F - w V F| + |w V F - w V U| + ((Q*L).choose 2 : ℝ)/p + (Q.choose 2 : ℝ)/Fintype.card Y := by
  exact Foundations.ParallelMACGame.security i F G a Q limit
