import Definitions.Def_Foundations_HORSTPlantedLayout
import Definitions.Def_Foundations_HORSTForgeryDriver
/-! # Carrying both HORST tables through the public-root call
The index of the planted image is public to the reduction. Its sampler keeps
the dummy preimage private, computes the root from the modified image table,
and carries both tapes forward for subsequent adaptive signing. -/
namespace Foundations.HORSTPlantedCarry
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree
open GeneralLamport.Native RSAHashWires RSAHashStages
open HORST (Index)
open HORSTPathMachine (leaves node)
open HORSTPlantedLayout
abbrev W := List Bool
attribute [local irreducible] Machine.run Machine.andThenLin RedPlant.machine HORSTPublicTree.rootM RSAHashStages.route Carry.onFirst RevocationTree.Call.single encodeTuple
theorem carryStage (a : Config) (pw key priv pub digest : W) (R : Machine)
    (hpriv : priv.length=RedTable.width a) (hpub : pub.length=RedTable.width a)
    (root : R.run (encodeTuple [pw,key,pub])=PMF.pure digest) :
    ((route (HORSTPlantedTree.layout a) (args a pw key)).M.andThenLin (Carry.onFirst R (limit a pw key))).run
      (RedHandler.state (encodeTuple [Signature.paramsWord a.q,pub]) priv [])=PMF.pure (encodeTuple [digest,key,priv,pub]) := by
  let z:=encodeTuple [pw,key,pub]
  have fit : (encodeTuple [z,key,priv,pub]).length≤limit a pw key := by
    simp [z,GGM.length_encodeTuple',limit,hpriv,hpub];omega
  have carry:=Carry.run_onFirst R (limit a pw key) z (encodeTuple [key,priv,pub]) (by simpa only [encodeTuple_cons] using fit)
  rw [Machine.run_andThenLin,prepared a pw key priv pub hpriv hpub,PMF.pure_bind]
  change (Carry.onFirst R _).run (encodeTuple [z,key,priv,pub])=_
  rw [encodeTuple_cons,carry,show R.run z=PMF.pure digest from root,PMF.pure_map]
  exact congrArg PMF.pure (encodeTuple_cons digest [key,priv,pub]).symm
end Foundations.HORSTPlantedCarry
