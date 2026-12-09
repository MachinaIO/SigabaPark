import Definitions.Def_Foundations_FourSymbolTests

open Foundations FourSymbolState FourSymbolTests Cslib.Probability.PMF

theorem solution  :
    let A := machine 0 [false,false,false,false] 4
    let real := (uniformOfFintype (Table × Fin 4)).map (encode ∘ (fun x : Table × Fin 4 => observation x.1 2 x.2))
    let ideal := (uniformOfFintype (Fin 4 × Fin 4)).map encode
    A.cost ≤ NextBitForward.adapterBudget 3 4 7 ∧
      A.acceptProb real = 4/96 ∧ A.acceptProb ideal = 1/16 ∧ A.acceptProb real < (1/4^2)*(1+1/4) := by
  intro A real ideal
  have he : ∀ z : Fin 4 × Fin 4, (encode z).drop 0=[false,false,false,false] ↔ (fun z : Fin 4 × Fin 4 => z=(0,0)) z := by decide
  have realLaw := accept (fun x : Table × Fin 4 => observation x.1 2 x.2) 0 [false,false,false,false]
  have idealLaw := accept (fun z : Fin 4 × Fin 4 => z) 0 [false,false,false,false]
  simp_rw [he] at realLaw idealLaw
  have hr : A.acceptProb real = 4/96 := by
    rw [show A.acceptProb real = _ from realLaw]
    unfold prob
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_setOf_eq]
    have h : (Finset.univ.filter (fun v : (Table × Fin 4) => (fun z : Fin 4 × Fin 4 => z=(0,0)) ((fun x : Table × Fin 4 => observation x.1 2 x.2) v))).card=4 := by decide
    rw [h]
    norm_num [Table,Fintype.card_perm,Nat.factorial]
  have hi : A.acceptProb ideal = 1/16 := by
    rw [show A.acceptProb ideal = _ from idealLaw]
    unfold prob
    rw [toOuterMeasure_uniformOfFintype_toReal]
    have h : (Finset.univ.filter (fun z : Fin 4 × Fin 4 => z=(0,0))).card=1 := by decide
    simp only [Set.mem_setOf_eq]
    rw [h]
    norm_num
  refine ⟨cost 0 [false,false,false,false] 4,hr,hi,?_⟩
  rw [hr]
  norm_num
