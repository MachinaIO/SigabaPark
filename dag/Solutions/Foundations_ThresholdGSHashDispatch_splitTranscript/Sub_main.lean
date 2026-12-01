import Definitions.Def_Foundations_ThresholdGSHashDispatch

open Foundations Foundations.ThresholdGSHashDispatch
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSProofNamespace
open ThresholdGSSeparatedReduction
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem solution (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (code : G → Word) (parse : Word → Option G)
    (A : Machine 3) (x : Word) (st : Finset Word × S) :
    let O := split I H localH g pk bit decrypt code parse
    ProbOracleComp.runWith O
      (ProbOracleComp.simulate (fun z => ProbOracleComp.query (route z)) (A.machine.runOracle A.time x)) st =
      A.runWith (ThresholdGSStrongWordClock.ports (ordinary (suite I) (combined H localH) g pk bit decrypt) code parse) x st := by
  exact Foundations.ThresholdGSHashDispatch.transcript I H localH g pk bit decrypt code parse A x st
