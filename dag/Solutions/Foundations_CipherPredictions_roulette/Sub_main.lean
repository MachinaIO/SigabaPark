import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem solution (p : Cipher.Params) (impl : Impl Cipher.sig)
    (encode : Fin 37 → List Bool) (bet : List Bool → PMF (Fin 4)) :
    let game := wager p impl encode bet wins
    let realP := (game PMF.pure true).toReal
    let idealP := (game (fun _ => PMF.pure 0) true).toReal
    idealP = 18/37 ∧ realP-18/37 ≤ |realP-idealP| := by
  dsimp only
  have hh (b : Fin 4) : ((uniformOfFintype (Fin 37)).map (fun r => wins r b)) true =
      (18 : ENNReal)/37 := by
    letI : DecidablePred (fun x : Fin 37 => x ∈ (fun r => wins r b) ⁻¹' {true}) :=
      fun x => inferInstanceAs (Decidable (wins x b = true))
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,
      toOuterMeasure_uniformOfFintype]
    have card : (Finset.univ.filter (fun x : Fin 37 => x ∈ (fun r => wins r b) ⁻¹' {true})).card = 18 := by
      fin_cases b <;> decide
    rw [card]; norm_num [div_eq_mul_inv]
  rw [independent p impl encode bet wins (PMF.pure 0) _ hh]
  have e : ((18:ENNReal)/37).toReal = 18/37 := by norm_num
  rw [e]
  exact ⟨rfl,le_abs_self _⟩
