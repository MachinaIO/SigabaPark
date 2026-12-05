import Definitions.Def_Foundations_OAEPChallengeReadHit
namespace Foundations.OAEPChallengeReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter
open Cslib.Interactive Cslib.Probability
open scoped ENNReal
theorem ideal_word_law (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg) :
    (coins w).map (padded w m)=uniformWord (w.msg+w.tag+w.seed) := by
  sorry
end Foundations.OAEPChallengeReadHit
