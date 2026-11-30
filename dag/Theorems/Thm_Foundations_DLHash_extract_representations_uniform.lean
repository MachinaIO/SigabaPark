import Definitions.Def_Foundations_DLHash_Post
import Definitions.Def_Foundations_DLHash_Machines

open SigabaNeo Foundations Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl

theorem Foundations.DLHash.extract_representations_uniform : ∃ K : ℕ, ∀ P : DLog.ZpParams, P.Valid → ∃ M : Machine,
    M.cost ≤ K*(P.width+1)^4 ∧ ∀ γ : ℕ, ∀ a b : List Bool,
      a.length = 2*DLHash.sw P → b.length = 2*DLHash.sw P → a ≠ b →
      DLHash.digest P γ a = DLHash.digest P γ b →
      ∃ x < P.q, P.elt x = P.elt γ ∧ M.run (encodeTuple [a,b]) = PMF.pure (P.desc.encScalar x) := by sorry
