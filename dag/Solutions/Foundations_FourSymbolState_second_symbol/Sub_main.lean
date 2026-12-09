import Definitions.Def_Foundations_FourSymbolState

open Foundations FourSymbolState Cslib.Probability.PMF

theorem solution  :
    let U := uniformOfFintype Table
    prob U (fun s => (observation s 0 0).2 = 0) = 14/24 ∧
      prob U (fun s => (observation s 0 0).2 = 0) ≠ 2/4 := by
  dsimp only
  unfold prob
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have h : (Finset.univ.filter (fun s : Table => (observation s 0 0).2 = 0)).card = 14 := by decide
  simp only [Set.mem_setOf_eq] at *
  rw [h]
  norm_num [Table,Fintype.card_perm,Nat.factorial]
