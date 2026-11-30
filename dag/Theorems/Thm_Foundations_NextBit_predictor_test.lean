import Definitions.Def_Foundations_Game
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations Cslib.Crypto Cslib.Crypto.PRG

theorem Foundations.NextBit.predictor_test {Seed : Type} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : Generator Seed (Fin m → Bool)) (i : Fin m) (P : Adversary (Fin i → Bool)) :
    G.advantage (predictionTest i P) = G.predictionAdvantage i P := by
  sorry
