import Definitions.Def_Foundations_OkamotoCheckedSource

namespace Foundations.OkamotoCheckedSource
open SigabaNeo Cslib ShamirRoot DLog SigmaShares IDHostCircuit
open SigmaOrRawFields (domain)
open OkamotoPublicRouting (pub)

open Classical in
theorem _root_.solution (P : ZpParams) (p : SigmaProtocol.Params) (v : P.Valid) (h y : ZMod P.q) (A : Machine)
    (D : PMF (List Bool × List Bool × List Bool))
    (raw : A.run (pub (P.elt h.val) ((Okamoto.model P v h).yword y))=D.map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (legal : ∀ z∈D.support,SigmaProtocol.IsChal p z.2.1) :
    (source P p A).M.run (pub (P.elt h.val) ((Okamoto.model P v h).yword y))=
      D.map (fun z => encodeTuple [[decide (Okamoto.Verify.Acc P v h y z.1 z.2.1 z.2.2)]]) := by
  apply Foundations.OkamotoCheckedSource.decision <;> assumption

end Foundations.OkamotoCheckedSource
