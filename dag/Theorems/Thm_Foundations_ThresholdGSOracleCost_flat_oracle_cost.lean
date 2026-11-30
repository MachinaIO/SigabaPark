import Definitions.Def_Foundations_ThresholdGSOracleCost

open Foundations
open Foundations.ThresholdGSOracleCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatSession ThresholdGSOracleTape
open Foundations.ThresholdGSOracleCost

theorem Foundations.ThresholdGSOracleCost.flat_oracle_cost : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSOracleCost.Inputs,
    (reduction (P:=i.modulus) i.p i.L i.num i.w i.b i.h i.ys i.A).cost≤K*(Foundations.ThresholdGSOracleCost.size i+1)^d := by
  sorry
