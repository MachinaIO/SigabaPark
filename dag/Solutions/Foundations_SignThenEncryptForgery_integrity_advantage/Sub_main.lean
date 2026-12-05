import Definitions.Def_Foundations_SignThenEncryptForgery

open Foundations Foundations.SignThenEncryptForgery Cslib SignThenEncryptCCA SignThenEncryptDummy

theorem solution {State : Type} (setup : PMF (Keys × State)) (dummy : W → W)
    (hw : ∀ z ∈ setup.support, Width z.1 dummy) (A : State → ProbOracleComp CIReply W) :
    let ci := fun b => setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (game K dummy b) (A s) []).map (fun z => win K z.1 z.2)
    let cca := fun b => setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (checkedHost K b) (distinguish K dummy (A s)) []).map Prod.fst
    let sig := setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (signer K) (forge K dummy (A s)) []).map (fun z => wins K z.2 z.1)
    ((ci false) true).toReal ≤ (sig true).toReal + |((cca false) true).toReal-((cca true) true).toReal| := by
  exact Foundations.SignThenEncryptForgery.advantage setup dummy hw A
