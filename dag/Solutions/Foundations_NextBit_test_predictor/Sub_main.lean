import Definitions.Def_Foundations_Game
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations Cslib.Crypto Cslib.Crypto.PRG

theorem solution {Seed : Type} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : Generator Seed (Fin m → Bool)) (A : Adversary (Fin m → Bool)) (hm : 0 < m) :
    ∃ i, G.advantage A / m ≤ G.predictionAdvantage i (nextBitPredictor A i) := by
  exact G.exists_div_le_predictionAdvantage A hm
