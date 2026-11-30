import Definitions.Def_Foundations_FourSymbolState

open Foundations FourSymbolState Cslib.Probability.PMF

theorem solution  :
    let U := uniformOfFintype (Table × Fin 4)
    prob U (fun x => observation x.1 2 x.2 = (0,0)) = 4/96 ∧
      prob U (fun x => observation x.1 2 x.2 = (0,0)) < (1/4^2)*(1+1/4) := by
  dsimp only
  unfold prob
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have h : (Finset.univ.filter (fun x : Table × Fin 4 => observation x.1 2 x.2 = (0,0))).card = 4 := by decide
  simp only [Set.mem_setOf_eq] at *
  rw [h]
  norm_num [Table,Fintype.card_perm,Nat.factorial]
