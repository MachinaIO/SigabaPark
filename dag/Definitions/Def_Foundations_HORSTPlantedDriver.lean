import Definitions.Def_Foundations_HORSTPlantedTranscript
import Definitions.Def_Foundations_HORSTPlantedExtract
/-! # Adaptive raw HORST inversion experiment with an externally supplied planted image
Both adversary stages are run after the challenge is planted. Only the root
is exposed before the signing query. The final raw forgery goes directly to
the coordinate extractor. All other preimages remain in the private sampler. -/
namespace Foundations.HORSTPlantedDriver
open SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native
open HORSTPlantedLayout HORSTPathMachine HORSTChallengeOpenings
abbrev W := List Bool
def slotIndex (a : Config) (q : Params) (depth : a.ids.length=2^q.depth) (j : Position.Idx a) : Fin (HORSTManyPaths.n q) :=
  ⟨j.val,by simpa only [HORSTManyPaths.n,← depth] using j.isLt⟩
open HORSTPlantedTranscript (rootAt transcript)
noncomputable def views (a : Config) (j : Position.Idx a) (q : Params) (f : W → W) (mask : W → W)
    (Ask Forge : Machine) (y : W) :=
  (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t =>
    let xs:=secrets a t
    let ys:=images a j y t
    (Ask.run (rootAt q f ys)).bind fun m => Forge.run (transcript q f xs ys mask m)
noncomputable def simulate (a : Config) (j : Position.Idx a) (q : Params) (B k b : ℕ) (src key : W) (H E Ask Forge : Machine) :=
  (init a j q k b src key H).andThenLin (HORSTForgeryDriver.driver B q k b key.length src H E Ask Forge)
noncomputable def inverter (a : Config) (j : Position.Idx a) (q : Params) (B L k b : ℕ) (src key : W) (H E Ask Forge : Machine) :=
  (simulate a j q B k b src key H E Ask Forge).andThenLin (HORSTPlantedExtract.extractor q L j.val E)
attribute [local irreducible] Machine.run Machine.andThenLin init HORSTForgeryDriver.driver
private theorem combine {I : Type} (p : PMF I) (g : I → W) (h : I → PMF W) (A B : Machine) (x : W)
    (first : A.run x=p.map g) (next : ∀ i,B.run (g i)=h i) :
    (A.andThenLin B).run x=p.bind h := by
  rw [Machine.run_andThenLin,first,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro i _
  exact next i
set_option maxHeartbeats 120000 in
theorem simulation (a : Config) (j : Position.Idx a) (q : Params) (B k b : ℕ) (src key : W) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (mask : W → W) (enc : ∀ m,E.run m=PMF.pure (mask m) ∧ (mask m).length=HORSTManyPaths.n q)
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    (y : W) (hy : y.length=a.p.outLen) :
    (simulate a j q B k b src key H E Ask Forge).run y=views a j q f mask Ask Forge y := by
  unfold simulate
  apply combine _ _ _ _ _ _ (HORSTPlantedState.distribution a j q k b src key H depth bits ht f hf call y hy)
  exact HORSTPlantedTranscript.tableLaw a j q B k b src key H E Ask Forge depth bits item ht f hf call mask enc time budget y hy
end Foundations.HORSTPlantedDriver
