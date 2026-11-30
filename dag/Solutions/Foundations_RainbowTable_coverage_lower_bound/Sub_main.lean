import Definitions.Def_Foundations_RainbowTableMultiplicity

open Foundations RainbowTable RainbowTableMultiplicity

theorem solution
    (step : ℕ → Word → Word) (n t : ℕ) (starts : List Word)
    (hw : ∀ i w, w.length=n → (step i w).length=n) (hs : ∀ w ∈ starts, w.length=n) :
    let xs := positions step starts t
    ((starts.length*t : ℕ) : ENNReal)^2 ≤
      (2:ENNReal)^n * (uniformWord n).toOuterMeasure (xs.toFinset : Set Word) * energy xs := by
  intro xs
  have hl : xs.length = starts.length*t := by simp [xs,positions,List.length_flatMap,cells_length]
  have width (w : Word) (h : w ∈ xs.toFinset) : w.length=n := by
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact width_cells n step hw 0 x (hs x hx) t w hm
  have mass : (uniformWord n).toOuterMeasure (xs.toFinset : Set Word) =
      xs.toFinset.card * ((2:ENNReal)^n)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_finset]
    calc
      _ = ∑ _w ∈ xs.toFinset, ((2:ENNReal)^n)⁻¹ :=
        Finset.sum_congr rfl (fun w h => CarterWegman.uniformWord_apply (width w h))
      _ = _ := by simp
  rw [mass,← hl]
  have cancel : (2:ENNReal)^n * ((2:ENNReal)^n)⁻¹ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  rw [show (2:ENNReal)^n * (xs.toFinset.card * ((2:ENNReal)^n)⁻¹) =
    xs.toFinset.card * ((2:ENNReal)^n * ((2:ENNReal)^n)⁻¹) by ac_rfl,cancel,mul_one]
  exact_mod_cast distinct_bound xs
