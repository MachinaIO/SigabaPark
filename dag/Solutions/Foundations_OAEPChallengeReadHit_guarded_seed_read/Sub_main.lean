import Definitions.Def_Foundations_OAEPChallengeReadHit
namespace Foundations.OAEPChallengeReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter
theorem _root_.solution {α : Type} (p : ROM.Params) (r v mask raw : Word) (st : ROM.State)
    (P : Script α) (a : α) :
    let keep := OAEPMaskRisk.put true v raw st
    let planted := OAEPMaskRisk.put true v raw (OAEPMaskRisk.put false r mask st)
    |(((lazyRun p P keep).map Prod.fst) a).toReal-(((lazyRun p P planted).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler p keep) P empty) (fun z => hit {false::r} z.2) := by
  exact OAEPChallengeReadHit.guarded p r v mask raw st P a
end Foundations.OAEPChallengeReadHit
