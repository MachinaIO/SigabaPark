import Definitions.Def_Foundations_IteratePassword

open Foundations

theorem solution {X S : Type} [DecidableEq X] (μ : PMF S) (H : X → X) (n : ℕ)
    (key : S → X) (A : S → IteratePassword.Policy X) (ε : ENNReal)
    (ow : ∀ q<n, IteratePassword.mass μ (fun s => IteratePassword.invert H (A s) q
      (IteratePassword.target H (key s) n q)) ≤ ε) :
    IteratePassword.mass μ (fun s => IteratePassword.tryLevels H (key s) n (A s) (List.range n)) ≤ n*ε ∧
    ∀ q : ℕ, ∀ y : X, ∀ P : IteratePassword.Policy X, (IteratePassword.candidate q y P).IsQueryBounded q ∧
      Cslib.OracleComp.interpret (fun x => PMF.pure (H x)) (IteratePassword.candidate q y P) =
        PMF.pure (P (IteratePassword.history H q y)) := by
  constructor
  · apply (IteratePassword.bound μ H n key A).trans
    calc
      _ ≤ ∑ _q ∈ Finset.range n, ε := Finset.sum_le_sum (fun q h => ow q (Finset.mem_range.mp h))
      _ = _ := by simp
  · exact fun q y P => IteratePassword.candidate_spec H q y P
