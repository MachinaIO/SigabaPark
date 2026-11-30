import Definitions.Def_Foundations_RainbowTable

open Foundations Foundations.RainbowTable

theorem solution
    (step : ℕ → Word → Word) (n t : ℕ) (rows : List (Word × Word))
    (width : ∀ r ∈ rows, r.1.length=n ∧ r.2.length=n) :
    (serialize rows).length = rows.length * (2*n) ∧
      (uniformWord n).toOuterMeasure ((rows.flatMap (fun r => cells step r.1 0 t)).toFinset :
        Set Word) ≤ (rows.length * t : ℕ) * ((1 : ENNReal) / 2^n) := by
  constructor
  · induction rows with
    | nil => simp [serialize]
    | cons r rs ih =>
      have hr := width r (List.mem_cons_self ..)
      have hj := ih (fun a ha => width a (List.mem_cons_of_mem _ ha))
      change (r.1 ++ r.2 ++ serialize rs).length = _
      simp [hj,hr.1,hr.2,Nat.succ_mul]; omega
  · apply (Cslib.BitString.toOuterMeasure_uniformList_finset_le ..).trans
    refine mul_le_mul' ?_ le_rfl
    apply Nat.cast_le.mpr
    apply (List.toFinset_card_le _).trans
    simp [List.length_flatMap,cells_length]
