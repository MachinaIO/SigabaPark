import Definitions.Def_Foundations_ThresholdRSAWordCost

open Foundations
open Foundations.ThresholdRSAWordCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ShamirRoot RSAHashWires RSAHashStages
open ThresholdRSAWordPort ThresholdRSAAuxPort
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAWordCost

theorem Foundations.ThresholdRSAWordCost.adaptive_uniform (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ) :
    (attacker A R rp n b e i k).cost≤overhead A.time R (localCost rp b e)*A.cost := by
  sorry
