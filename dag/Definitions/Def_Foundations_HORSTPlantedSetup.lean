import Definitions.Def_Foundations_HORSTPlantedCarry
import Definitions.Def_Foundations_HORSTForgeryDriver
/-! # Computing the HORST root while retaining the sampled private state
The index of the planted image is public to the reduction. Its sampler keeps
the dummy preimage private, computes the root from the modified image table,
and carries both tapes forward for subsequent adaptive signing. -/
namespace Foundations.HORSTPlantedSetup
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree
open GeneralLamport.Native RSAHashWires RSAHashStages
open HORST (Index)
open HORSTPathMachine (leaves node)
open HORSTPlantedLayout
abbrev W := List Bool
attribute [local irreducible] Machine.run Machine.andThenLin RedPlant.machine HORSTPublicTree.rootM RSAHashStages.route Carry.onFirst RevocationTree.Call.single encodeTuple
set_option maxHeartbeats 80000 in
theorem setup (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : W) (H : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (y : W) (hy : y.length=a.p.outLen) (t : Hybrid.Table a) :
    let pw:=adsPw (HORSTPublicTree.params q) b
    ((route (HORSTPlantedTree.layout a) (args a pw key)).M.andThenLin
      (Carry.onFirst (RevocationTree.Call.single (HORSTPublicTree.rootM q k b key.length src H)) (limit a pw key))).run
        (RedHandler.state (encodeTuple [Signature.paramsWord a.q,encodeTuple (images a j y t)]) (encodeTuple (secrets a t)) [])=
        PMF.pure (state a j q key f y t) := by
  intro pw
  let xs:=secrets a t
  let ys:=images a j y t
  let g:=grid q.depth ys
  have len : ys.length=2^q.depth := by simpa [ys,images] using depth
  have flat : leaves q.depth g=ys:=flatten q.depth ys len
  have yw:=imageWidth a j y t hy
  have xw : ∀ z∈xs,z.length=a.p.outLen := by
    intro z hz;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz;exact PRF.funWord_length _
  have s : (encodeTuple xs).length=RedTable.width a := by rw [Glue.length_encodeTuple_eq _ _ xw];simp [xs,secrets,RedTable.width]
  have u : (encodeTuple ys).length=RedTable.width a := by rw [Glue.length_encodeTuple_eq _ _ yw];simp [ys,images,RedTable.width]
  have width (i : Index q.depth) : (g i).length=q.digestLen := (yw _ (member _ _ len i)).trans bits
  have rootLaw:=(HORSTPublicTree.publicPaths q k b src key H ht f hf call g width (fun _ => false)).1
  rw [flat] at rootLaw
  let R:=RevocationTree.Call.single (HORSTPublicTree.rootM q k b key.length src H)
  have rootEq : R.run (encodeTuple [pw,key,encodeTuple ys])=PMF.pure (HORST.tree (node f) q.depth g) := by
    unfold R
    rw [RevocationTree.Call.single_run,rootLaw,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  exact HORSTPlantedCarry.carryStage a pw key (encodeTuple xs) (encodeTuple ys) (HORST.tree (node f) q.depth g) R s u rootEq

end Foundations.HORSTPlantedSetup
