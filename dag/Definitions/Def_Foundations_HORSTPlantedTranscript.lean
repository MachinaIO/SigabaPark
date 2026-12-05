import Definitions.Def_Foundations_HORSTPlantedState
import Definitions.Def_Foundations_HORSTPlantedExtract
/-! # Adaptive raw HORST inversion experiment with an externally supplied planted image
Both adversary stages are run after the challenge is planted. Only the root
is exposed before the signing query. The final raw forgery goes directly to
the coordinate extractor. All other preimages remain in the private sampler. -/
namespace Foundations.HORSTPlantedTranscript
open SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native
open HORSTPlantedLayout HORSTPathMachine HORSTChallengeOpenings
abbrev W := List Bool
def rootAt (q : Params) (f : W → W) (ys : List W) := HORST.tree (node f) q.depth (grid q.depth ys)
def transcript (q : Params) (f : W → W) (xs ys : List W) (mask : W → W) (m : W) :=
  encodeTuple [encodeTuple [encodeTuple (select (mask m) (HORSTManyPaths.openings xs (proofs q f (grid q.depth ys))))],rootAt q f ys,m]
attribute [local irreducible] Machine.run Machine.andThenLin HORSTForgeryDriver.driver encodeTuple
set_option maxHeartbeats 70000 in
theorem tableLaw (a : Config) (j : Position.Idx a) (q : Params) (B k b : ℕ) (src key : W) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (mask : W → W) (enc : ∀ m,E.run m=PMF.pure (mask m) ∧ (mask m).length=HORSTManyPaths.n q)
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    (y : W) (hy : y.length=a.p.outLen) (t : Hybrid.Table a) :
    (HORSTForgeryDriver.driver B q k b key.length src H E Ask Forge).run (state a j q key f y t)=
      (Ask.run (rootAt q f (images a j y t))).bind fun m => Forge.run (transcript q f (secrets a t) (images a j y t) mask m) := by
  let xs:=secrets a t
  let ys:=images a j y t
  let X:=grid q.depth xs
  let Y:=grid q.depth ys
  have xl : xs.length=2^q.depth := by simpa [xs,secrets] using depth
  have yl : ys.length=2^q.depth := by simpa [ys,images] using depth
  have xw : ∀ z∈xs,z.length=a.p.outLen := by intro z hz;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz;exact PRF.funWord_length _
  have yw:=imageWidth a j y t hy
  have sec (i) : (X i).length=q.itemLen := (xw _ (HORSTPlantedLayout.member _ xs xl i)).trans item
  have wid (i) : (Y i).length=q.digestLen := (yw _ (HORSTPlantedLayout.member _ ys yl i)).trans bits
  have xf : leaves q.depth X=xs:=flatten _ _ xl
  have yf : leaves q.depth Y=ys:=flatten _ _ yl
  have xlen : (encodeTuple xs).length=RedTable.width a := by rw [Glue.length_encodeTuple_eq _ _ xw];simp [xs,secrets,RedTable.width]
  have ylen : (encodeTuple ys).length=RedTable.width a := by rw [Glue.length_encodeTuple_eq _ _ yw];simp [ys,images,RedTable.width]
  have rl:=HORSTPublicTree.treeWidth q.digestLen f hf q.depth Y wid
  have fit : ∀ v∈[HORST.tree (node f) q.depth Y,key,encodeTuple (leaves q.depth X),encodeTuple (leaves q.depth Y)],v.length≤B := by
    rw [xf,yf];intro v hv;rcases List.mem_cons.mp hv with rfl|hv
    · omega
    rcases List.mem_cons.mp hv with rfl|hv
    · omega
    rcases List.mem_cons.mp hv with rfl|hv
    · omega
    have eq : v=encodeTuple ys := by simpa using hv
    rw [eq];omega
  have law:=HORSTForgeryDriver.forging B q k b src key H E Ask Forge ht f hf call Y X wid sec mask (fun m _ => enc m) fit time
  dsimp only at law
  rw [xf,yf] at law
  exact law
end Foundations.HORSTPlantedTranscript
