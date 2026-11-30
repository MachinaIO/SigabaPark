import Definitions.Def_Foundations_SigmaMultiExtract

open Foundations.SigmaMultiExtract Foundations.SigmaSchedule Foundations.SigmaCompose
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] [DecidableEq C] {B : ℕ} (P : Protocol C X Y T Z) (A : Strategy C Y T Z B)

/-- Theorem 19.24. For positive B and tolerance at least 2B/N, the global ceiling of 2B divided by the tolerance bounds the replay budget for simultaneous extraction. -/
theorem Foundations.SigmaMultiExtract.ceiling_budget (hB : 0<B) (θ : ℝ) (ht : 0<θ)
    (hn : 2*(B:ℝ)/(Fintype.card C) ≤ θ) :
    let k := ⌈2*(B:ℝ)/θ⌉₊
    avg (fun p : (Fin B → C) × (Fin B → Fin k → C) =>
      if failed P A p.1 p.2 then (1:ℝ) else 0) ≤ θ := by
  sorry
