import Definitions.Def_Foundations_IDFreshBudget

open SigabaNeo Cslib Foundations Foundations.IDNamedFork Foundations.IDSingleChallenge

/-- The normalized four-channel client asks at most one challenge per slot on every possible path. -/
theorem solution (r h : ℕ) (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :
    let u := IDSingleChallenge.program (r:=r) (h:=h) A x bits views good
    OracleComp.interpret (fresh h) u=(Probability.PMF.uniformOfFintype (Fin r → C h)).map fun v =>
      (OracleComp.runWithAnswers (fun _ => false) u (List.ofFn v)).1 := by
  exact IDFreshBudget.bank r h A x bits views good
