import Definitions.Def_Foundations_FDHSingleQueryPin

open Foundations SigabaNeo Cslib ROM FDHSingleQueryPin

/-- Point-mass single-query transcript laws suffice to fix all verifier coins while preserving the joint reply and private oracle state. -/
theorem solution {S : Type} (A : Machine 1) (x : Word) (q : Q) (f : Word → Word)
    (tests : ∀ y,A.runWith (test y) x []=PMF.pure (f y,[q]))
    (O : Q → StateT S PMF Word) (s : S) :
    (machine A).runWith O x s=(O q s).map (Prod.map f id) := by
  exact FDHSingleQueryPin.run A x q f tests O s
