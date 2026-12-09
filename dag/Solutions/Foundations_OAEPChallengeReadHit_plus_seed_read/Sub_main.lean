import Definitions.Def_Foundations_OAEPChallengeReadHit
namespace Foundations.OAEPChallengeReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter
theorem _root_.solution {α : Type} (w : OAEPPlusROM.Widths) (r m s mask tag raw : Word) (st : ROM.State)
    (P : Script α) (a : α) :
    let p := OAEPPlusROM.params w
    let keep := OAEPMaskRisk.put true (false::s) raw st
    let planted := OAEPMaskRisk.put true (false::s) raw
      (OAEPPlusFreshChallenge.put false true (r++m) tag (OAEPPlusFreshChallenge.put false false r mask st))
    let targets : Set Word := {false::false::r,false::true::(r++m)}
    |(((lazyRun p P keep).map Prod.fst) a).toReal-(((lazyRun p P planted).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler p keep) P empty) (fun z => hit targets z.2) := by
  exact OAEPChallengeReadHit.plus w r m s mask tag raw st P a
end Foundations.OAEPChallengeReadHit
