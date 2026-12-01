import Definitions.Def_Foundations_HORSTPublicTree
import Definitions.Def_Foundations_GeneralLamportRedPlant

/-! # Computing the HORST public root in the single-image inversion game
The planted image arrives on the input tape. The reducer draws the other
preimages, substitutes the challenge at the selected public coordinate, then
runs the public-image compression tree. -/
namespace Foundations.HORSTPlantedTree
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree MerkleTree.MTI MerkleTree.MTQ
open MerkleTree.MTS GeneralLamport.Native RSAHashWires RSAHashStages
abbrev W := List Bool

def layout (a : Config) := [2*((Signature.paramsWord a.q).length+RedTable.width a)+2,RedTable.width a,0]
def packet (a : Config) (pw key : W) := tuple [.literal pw,.literal key,
  .payload (RedTable.width a) (.drop (2*(Signature.paramsWord a.q).length+1) (.reg 0))]
theorem prepare (a : Config) (pw key priv pub : W) (hs : priv.length=RedTable.width a)
    (hp : pub.length=RedTable.width a) :
    (route (layout a) (packet a pw key)).M.run (RedHandler.state (encodeTuple [Signature.paramsWord a.q,pub]) priv [])=
      PMF.pure (encodeTuple [pw,key,pub]) := by
  rw [RedHandler.state,route_run _ _ _ (by simp [layout,PRFMAC.length_two,hs,hp];omega)]
  simp only [packet,eval_tuple,List.map_cons,List.map_nil,eval,List.getElem?_cons_zero,Option.getD_some,List.getD]
  have drop : (encodeTuple [Signature.paramsWord a.q,pub]).drop (2*(Signature.paramsWord a.q).length+1)=MultiTapeTM.frame pub := by
    rw [encodeTuple_cons,encodeTuple_single,←length_frame,List.drop_left]
  have eq:=payload_frame pub []
  simp only [List.append_nil] at eq
  simp [drop,←hp,eq]

noncomputable def reducer (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : W) (H : Machine) :=
  (RedPlant.machine a j).M.andThenLin ((route (layout a) (packet a (adsPw (HORSTPublicTree.params q) b) key)).M.andThenLin
    (HORSTPublicTree.rootM q k b key.length src H))
end Foundations.HORSTPlantedTree
