import Definitions.Def_Foundations_OkamotoCheckedCapture

namespace Foundations.OkamotoCheckedSource
open SigabaNeo Cslib ShamirRoot DLog SigmaShares IDHostCircuit
open SigmaOrRawFields (domain)
open OkamotoPublicRouting (pub)
open Classical in
theorem decision (P : ZpParams) (p : SigmaProtocol.Params) (v : P.Valid) (h y : ZMod P.q) (A : Machine)
    (D : PMF (List Bool × List Bool × List Bool))
    (raw : A.run (pub (P.elt h.val) ((Okamoto.model P v h).yword y))=D.map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (legal : ∀ z∈D.support,SigmaProtocol.IsChal p z.2.1) :
    (source P p A).M.run (pub (P.elt h.val) ((Okamoto.model P v h).yword y))=
      D.map (fun z => encodeTuple [[decide (Okamoto.Verify.Acc P v h y z.1 z.2.1 z.2.2)]]) := by
  have wy : ((Okamoto.model P v h).yword y).length=P.width := by change (LinearSigma.groupWord P v y).length=_;rw [ChaumPedersen.Commit.group_eq];exact ElGamalM.ElG.length_elt _
  rw [run P p A _ (width P _ _ (ElGamalM.ElG.length_elt _) wy),raw,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have eq := GGMHM.encodeTuple_append' [P.elt h.val,(Okamoto.model P v h).yword y] [z.1,z.2.1,z.2.2]
  exact (congrArg (Okamoto.PublicCheck.machineV P p).run eq.symm).trans (Okamoto.PublicCheck.run_verify P p v h y _ _ _ (legal z hz))
end Foundations.OkamotoCheckedSource
