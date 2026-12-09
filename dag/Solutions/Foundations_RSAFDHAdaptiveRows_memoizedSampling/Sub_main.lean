import Definitions.Def_Foundations_RSAFDHAdaptiveRows

open Foundations RSAFDHAdaptiveRows
open SigabaNeo Cslib ROM FDHWholeOracle
open Foundations.RSAFDHAdaptiveRows

/-- For every adaptive probabilistic client, drawing native RSA rows on first access exactly reproduces the independent eager bank, including its timeout behavior. -/
theorem solution {α : Type} (w e b T n y d : ℕ) (marks : Fin d → Bool)
    (C : ProbOracleComp (fun _ : Fin d => Word) α) :
    ((Probability.PMF.pi (fun i => bank w e b T n y (marks i))).bind
      (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun i => PMF.pure (code (cap w e b T) (f i)))) C)) =
      ((OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun i => memoize (fun j => fresh w e b T n y (marks j)) i)) C).run []).map Prod.fst := by
  exact RSAFDHAdaptiveRows.adaptive w e b T n y d marks C
