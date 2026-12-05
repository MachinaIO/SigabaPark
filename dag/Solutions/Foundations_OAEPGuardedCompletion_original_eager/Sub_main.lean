import Definitions.Def_Foundations_OAEPGuardedCompletion

namespace Foundations.OAEPGuardedCompletion
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPJournalInterpreter OAEPTDFPublicSearch


theorem _root_.solution (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    let p := OAEPMaskingROM.params f.h f.z
    (OAEPGuardedGame.game f D A b).map (fun z => (z.1,z.2.1)) =
      (TDF.keyGen D.t D.impl).bind fun k =>
        (Probability.PMF.pi (fun _ : OAEPBoundedEager.Key p.maxInput =>
          Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind fun t =>
          A.runWith (fun q s => eager p t (service f (forward D k.1) (inverse D k.2) b q s))
            (encodeTuple [TDF.paramsWord D.t,unary f.h,unary f.z,f.digest,k.1]) [] := by
  exact original f D A b

end Foundations.OAEPGuardedCompletion
