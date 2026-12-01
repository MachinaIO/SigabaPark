import Definitions.Def_Foundations_OAEPJournalInterpreter

namespace Foundations.OAEPJournalInterpreter
open Cslib SigabaNeo ROM
variable {I S α : Type}

theorem _root_.solution (p : Params) (svc : I → S → Script (Word × S))
    (P : ProbOracleComp (fun _ : I => Word) α) (s : S) :
    (ProbOracleComp.runWith (layered p svc) P (s,empty)).map (fun z => (z.1,z.2.1)) =
      (Probability.PMF.pi (fun _ : OAEPBoundedEager.Key p.maxInput =>
        Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind
      (fun t => ProbOracleComp.runWith (fun i s => eager p t (svc i s)) P s) := by
  exact adaptive p svc P s

end Foundations.OAEPJournalInterpreter
