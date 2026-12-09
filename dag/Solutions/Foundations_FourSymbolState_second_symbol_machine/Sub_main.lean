import Definitions.Def_Foundations_FourSymbolTests

open Foundations FourSymbolState FourSymbolTests Cslib.Probability.PMF

theorem solution  :
    let A := machine 2 [false,false] 4
    let real := (uniformOfFintype Table).map (encode ∘ (fun s : Table => observation s 0 0))
    let ideal := (uniformOfFintype (Fin 4 × Fin 4)).map encode
    A.cost ≤ NextBitForward.adapterBudget 3 4 7 ∧
      A.acceptProb real = 14/24 ∧ A.acceptProb ideal = 1/4 ∧ A.acceptProb real ≠ 2/4 := by
  intro A real ideal
  have he : ∀ z : Fin 4 × Fin 4, (encode z).drop 2=[false,false] ↔ (fun z : Fin 4 × Fin 4 => z.2=0) z := by decide
  have realLaw := accept (fun s : Table => observation s 0 0) 2 [false,false]
  have idealLaw := accept (fun z : Fin 4 × Fin 4 => z) 2 [false,false]
  simp_rw [he] at realLaw idealLaw
  have hr : A.acceptProb real = 14/24 := by
    rw [show A.acceptProb real = _ from realLaw]
    unfold prob
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_setOf_eq]
    have h : (Finset.univ.filter (fun v : Table => (fun z : Fin 4 × Fin 4 => z.2=0) ((fun s : Table => observation s 0 0) v))).card=14 := by decide
    rw [h]
    norm_num [Table,Fintype.card_perm,Nat.factorial]
  have hi : A.acceptProb ideal = 1/4 := by
    rw [show A.acceptProb ideal = _ from idealLaw]
    unfold prob
    rw [toOuterMeasure_uniformOfFintype_toReal]
    have h : (Finset.univ.filter (fun z : Fin 4 × Fin 4 => z.2=0)).card=4 := by decide
    simp only [Set.mem_setOf_eq]
    rw [h]
    norm_num
  refine ⟨cost 2 [false,false] 4,hr,hi,?_⟩
  rw [hr]
  norm_num
