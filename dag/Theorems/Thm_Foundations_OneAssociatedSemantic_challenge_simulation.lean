import Definitions.Def_Foundations_OneAssociatedSemantic

open Foundations
open Cslib SigabaNeo OneAssociatedGame AuthenticatedRejection
open Foundations.OneAssociatedSemantic

theorem Foundations.OneAssociatedSemantic.challenge_simulation (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    (OneAssociatedGame.game p E M b true A).map (fun z => (z.1,z.2.1)) =
    (uniformWord p.mac.keyLen).bind fun km => (uniformWord p.cipher.keyLen).bind fun ke =>
      (ProbOracleComp.runWith (Cipher.ssOracle p.cipher E b ke)
        (route p M km (A.machine.runOracle A.time (publicWord p)) []) false).map Prod.fst := by
  sorry
