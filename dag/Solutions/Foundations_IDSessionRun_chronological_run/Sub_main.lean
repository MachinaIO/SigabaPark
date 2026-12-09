import Definitions.Def_Foundations_IDSessionRun

open SigabaNeo Cslib Foundations Foundations.IDSessionRun Foundations.IDSessionResume Foundations.IDSingleChallenge Foundations.IDNamedFork

/-- The equivalence is in the free oracle program, so arbitrary interactive challenge policies and subsequent continuations preserve it. -/
theorem solution (r h : ℕ) (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :
    client (r:=r) (h:=h) A x bits views good=
      arrange <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record
        (program (r:=r) (h:=h) A x bits views good)).run []) := by
  exact IDSessionRun.run r h A x bits views good
