import Definitions.Def_Foundations_IDDirectSlotGame
import Definitions.Def_Foundations_IDDirectSlotCost
import Definitions.Def_Foundations_IDWitnessBudget
/-! # Machine for direct-game witness extraction
The one-slot embedding calls the original verifier and the generated-key extractor. -/
namespace Foundations.IDDirectGeneratedFork
open SigabaNeo Cslib SigmaProtocol IDHostCircuit
structure Instance where
  R : Relation
  p : Params
  J : Impl sig
  d : ID.Params
  I : Impl ID.sig
  A : Machine 3
noncomputable def client (i : Instance) := IDDirectSlotPort.machine i.A (IDHonestReply.limit i.I)
noncomputable def job (i : Instance) : IDWitnessBudget.Job :=
  ⟨i.R,i.p,i.J,i.d,IDDirectPublicViews.protocol i.I,client i,1,IDDirectPublicViews.sampler i.p.chalLen⟩
noncomputable def machine (i : Instance) := IDPublicWitness.build 1 i.R i.p i.J i.d
  (IDDirectPublicViews.protocol i.I) (client i) (IDDirectPublicViews.sampler i.p.chalLen)
end Foundations.IDDirectGeneratedFork
