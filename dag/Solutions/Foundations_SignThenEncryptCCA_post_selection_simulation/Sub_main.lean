import Definitions.Def_Foundations_SignThenEncryptCCA

open Foundations Foundations.SignThenEncryptCCA Cslib


theorem solution (K : Keys) {α : Type} (A : ProbOracleComp (fun _ : Q => Option W) α)
    (b : Bool) (l : List W) (width : ∀ (m n u v : W), m.length = n.length →
      u ∈ (K.sign true m K.receiver).eval.support →
      v ∈ (K.sign true n K.receiver).eval.support → u.length = v.length) :
    ProbOracleComp.runWith (checkedHost K b) (ProbOracleComp.simulate (handler K) A) l =
    ProbOracleComp.runWith (direct K b) A l := by
  exact Foundations.SignThenEncryptCCA.checked_simulation K A b l width
