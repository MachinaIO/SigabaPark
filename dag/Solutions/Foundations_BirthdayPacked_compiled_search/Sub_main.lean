import Definitions.Def_Foundations_BirthdayPacked

open SigabaNeo Foundations Foundations.BirthdayPacked

theorem solution (k n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool) :
    let M := BirthdaySearchMachine.machine k n t
    M.cost ≤ BirthdaySearchMachine.budget k n t ∧
    (DistinctDigest.collision H v → ∃ w, M.run (pack H v) = PMF.pure w ∧ winning H w) := by
  exact ⟨BirthdaySearchMachine.cost ..,fun h => ⟨_,BirthdaySearchMachine.law _ _ _ _ (length_pack H v).le,
    extracts H v h⟩⟩
