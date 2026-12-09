import Definitions.Def_Foundations_OAEPGuardedCacheReply
namespace Foundations.OAEPGuardedCacheReply
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPMaskingROM
open OAEPGuardedCacheGame OAEPTDFPublicSearch
open scoped ENNReal
theorem _root_.solution (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (dom : uniformDomain f D) (c : Word) (st : ROM.State) :
    let μ := decrypt f D pk sk c st
    decryptCached f D pk sk c st=μ.map (fun z => (answer f (forward D pk) st c,z.2)) := by
  exact OAEPGuardedCacheReply.replace f D hc pk sk hk dom c st
end Foundations.OAEPGuardedCacheReply
