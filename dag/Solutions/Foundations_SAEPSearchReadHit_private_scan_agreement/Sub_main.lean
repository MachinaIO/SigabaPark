import Definitions.Def_Foundations_SAEPSearchReadHit
namespace Foundations.SAEPSearchReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPSharedScripts OAEPTranscriptSearch
open OAEPChecksumSearch OAEPChallengeReadHit
open OAEPPlusROM
theorem _root_.solution (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (y : Word) (log : List Word)
    (miss : ∀ addr∈log, addr.drop (2+w.msg)≠r) (s : ROM.State) :
    ProbOracleComp.runWith (handler (params w) st) (scan true w F y (log.filterMap (splitKey true w))) s =
      ProbOracleComp.runWith (handler (params w) altered) (scan true w F y (log.filterMap (splitKey true w))) s := by
  exact SAEPSearchReadHit.search w st altered m r hr same F y log miss s
end Foundations.SAEPSearchReadHit
