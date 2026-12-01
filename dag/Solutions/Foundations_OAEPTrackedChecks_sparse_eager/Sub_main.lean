import Definitions.Def_Foundations_OAEPTrackedChecks

namespace Foundations.OAEPTrackedChecks
open Cslib SigabaNeo ROM FOFalsePositive OAEPCheckCommands OAEPChecksumClient OAEPPlusROM
open scoped ENNReal


theorem _root_.solution {ops : ℕ} {S : Type} (w : Widths)
    (svc : Fin ops × Word → S → PMF (Action (X w) (R w) (Claim w) S))
    (A : Machine ops) (arg : Word) (s : S × K w) :
    ((A.runWith (handler svc (sparse w)) arg s).bind fun z => (journal w z.2).map (z.1,·))=
      (journal w s).bind (fun st => A.runWith (handler svc (exposed w)) arg st) := by
  exact adaptive w svc A arg s

end Foundations.OAEPTrackedChecks
