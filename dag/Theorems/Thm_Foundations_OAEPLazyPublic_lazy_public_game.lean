import Definitions.Def_Foundations_OAEPLazyPublic

namespace Foundations.OAEPLazyPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPJournalInterpreter OAEPSharedPorts OAEPSharedScripts
open OAEPChecksumTables OAEPPublicLedgerGame OAEPTranscriptSearch
open scoped ENNReal


theorem lazy_public_game (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3) (b : Bool) (arg : Word) :
    OAEPOriginalPublic.publicGame sa w F A b arg=game sa w F A b arg := by
  sorry

end Foundations.OAEPLazyPublic
