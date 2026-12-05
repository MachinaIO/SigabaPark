import Definitions.Def_Foundations_BirthdayPacked

open SigabaNeo Foundations Foundations.BirthdayPacked

theorem Foundations.BirthdayPacked.compiled_search (k n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool) :
    let M := BirthdaySearchMachine.machine k n t
    M.cost ≤ BirthdaySearchMachine.budget k n t ∧
    (DistinctDigest.collision H v → ∃ w, M.run (pack H v) = PMF.pure w ∧ winning H w) := by
  sorry
