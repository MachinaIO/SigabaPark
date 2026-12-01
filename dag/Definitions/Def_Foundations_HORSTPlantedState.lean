import Definitions.Def_Foundations_HORSTPlantedSetup
import Definitions.Def_Foundations_HORSTForgeryDriver
/-! # Initializing the complete private HORST state from an inversion challenge
The index of the planted image is public to the reduction. Its sampler keeps
the dummy preimage private, computes the root from the modified image table,
and carries both tapes forward for subsequent adaptive signing. -/
namespace Foundations.HORSTPlantedState
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree
open GeneralLamport.Native RSAHashWires RSAHashStages
open HORST (Index)
open HORSTPathMachine (leaves node)
open HORSTPlantedLayout
abbrev W := List Bool
attribute [local irreducible] Machine.run Machine.andThenLin RedPlant.machine HORSTPublicTree.rootM RSAHashStages.route Carry.onFirst RevocationTree.Call.single encodeTuple
private theorem pipeline {I : Type} (p : PMF I) (g h : I → W) (A B : Machine) (x : W)
    (first : A.run x=p.map g) (next : ∀ i,B.run (g i)=PMF.pure (h i)) :
    (A.andThenLin B).run x=p.map h := by
  rw [Machine.run_andThenLin,first,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro i _
  exact next i

theorem distribution (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : W) (H : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (y : W) (hy : y.length=a.p.outLen) :
    (init a j q k b src key H).run y=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).map (state a j q key f y) := by
  let g (t : Hybrid.Table a) := RedHandler.state (encodeTuple [Signature.paramsWord a.q,encodeTuple (images a j y t)]) (encodeTuple (secrets a t)) []
  unfold init
  exact pipeline _ g _ _ _ y (RedPlant.machine_run a j y hy)
    (HORSTPlantedSetup.setup a j q k b src key H depth bits ht f hf call y hy)
end Foundations.HORSTPlantedState
