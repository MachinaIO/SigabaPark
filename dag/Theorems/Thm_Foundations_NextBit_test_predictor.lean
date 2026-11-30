import Definitions.Def_Foundations_Game
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations Cslib.Crypto Cslib.Crypto.PRG

theorem Foundations.NextBit.test_predictor {Seed : Type} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : Generator Seed (Fin m → Bool)) (A : Adversary (Fin m → Bool)) (hm : 0 < m) :
    ∃ i, G.advantage A / m ≤ G.predictionAdvantage i (nextBitPredictor A i) := by
  sorry
