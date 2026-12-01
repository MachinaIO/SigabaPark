import Definitions.Def_Foundations_OAEPBoundedEager

namespace Foundations.OAEPBoundedEager
open SigabaNeo Cslib ROM


theorem _root_.solution {α : Type} (p : Params) (P : ProbOracleComp (fun _ : Bool × Word => Word) α) :
    (ProbOracleComp.runWith (fun q : Bool × Word => ROM.hash p q.1 q.2) P empty).map Prod.fst =
      (Probability.PMF.pi (fun _ : Key p.maxInput => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind
        (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun k => PMF.pure (List.ofFn (f k)))) (ProbOracleComp.simulate (call p.maxInput) P)) := by
  exact exact_game p P

end Foundations.OAEPBoundedEager
