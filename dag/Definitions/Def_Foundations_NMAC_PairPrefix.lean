import Definitions.Def_Foundations_NMAC_Pairs

/-! # The answer-length obstruction in the NMAC pair comparison

For every cutoff, two deterministic fresh-answer oracles agree on the prefix
of every reply visible within that cutoff. On a two-entry valid table they
give opposite results for the comparison in Red2Law. -/

namespace Foundations.NMAC.PairPrefix
open SigabaNeo Cslib

def entries : VTab := [([[false]], []), ([[true]], [])]

def replies (T : ℕ) (different : Bool) (xs : List (List Bool)) : List Bool :=
  List.replicate T false ++ [different && decide (xs = [[true],[false]])]

theorem agree (T : ℕ) (xs : List (List Bool)) :
    (replies T false xs).take T = (replies T true xs).take T := by
  simp [replies]

theorem compare (T : ℕ) (d : Bool) :
    pairOut 1 (fun xs => PMF.pure (replies T d xs)) entries 0 1 = PMF.pure [!d] := by
  cases d <;> simp [pairOut, entries, extB, replies]

theorem no_bounded_comparison (T : ℕ) :
    ¬ ∃ test : (List (List Bool) → List Bool) → PMF (List Bool),
      ∀ g : List (List Bool) → List Bool,
        test (fun xs => (g xs).take T) = pairOut 1 (fun xs => PMF.pure (g xs)) entries 0 1 := by
  rintro ⟨test,h⟩
  have h0 := h (replies T false)
  have h1 := h (replies T true)
  rw [compare] at h0 h1
  rw [show (fun xs => (replies T false xs).take T) = _ from funext (agree T)] at h0
  have he := h0.symm.trans h1
  have hs := congrArg PMF.support he
  simp at hs

end Foundations.NMAC.PairPrefix
