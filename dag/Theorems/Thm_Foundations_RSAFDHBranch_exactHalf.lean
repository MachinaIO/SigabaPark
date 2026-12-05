import Definitions.Def_Foundations_RSAFDHBranch

open Foundations RSAFDHBranch RevealInversion

/-- In the random-function hybrid of ROM RSA-FDH, exactly half of accepted fresh forgeries use the hidden branch. This factor of two holds for every fixed root table and bounded adaptive signing strategy, independently of the signing and hash query counts. -/
theorem Foundations.RSAFDHBranch.exactHalf {I X Y : Type} [Fintype I] [DecidableEq I] [DecidableEq Y]
    (f : X → Y) (A : Strategy I (Bool × X) (Bool → Y)) (roots : I → Bool → X) (t : ℕ) :
    (∑ j : I, ∑ bits : I → Bool, if (branch f A roots t bits j).isSome then (1 : ℕ) else 0) =
      2 * ∑ j : I, ∑ bits : I → Bool,
        if branch f A roots t bits j = some (!(bits j)) then (1 : ℕ) else 0 := by sorry
