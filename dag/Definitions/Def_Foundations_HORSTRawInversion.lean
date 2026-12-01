import Definitions.Def_Foundations_HORSTPlantedDriver
/-! # Success probability of the planted HORST tape inverter
A legal forged opening of the planted digest is counted directly in the raw
two-stage forgery experiment, and every such output is mapped to a preimage
by the same compiled inverter. Malformed and unrelated outputs require no
assumption about the behavior of the extractor. -/
namespace Foundations.HORSTRawInversion
open SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native HORSTPlantedDriver
abbrev W := List Bool
def good (q : Params) (L : ℕ) (j : Fin (HORSTManyPaths.n q)) (P : W → Finset (Fin (HORSTManyPaths.n q))) (F : W → W) (y raw : W) : Prop :=
  ∃ m ss x path, raw=encodeTuple [m,encodeTuple ss] ∧ j∈P m ∧
    (∀ w∈ss,w.length=HORSTManyPaths.openingLen q) ∧ ss.length=(ordered (P m)).length ∧
    (encodeTuple [m,encodeTuple ss]).length≤L ∧ (encodeTuple [mask (P m),encodeTuple ss]).length≤L ∧
    x.length=q.itemLen ∧ path.length=HORSTManyPaths.proofLen q ∧
    ss[(ordered (P m)).idxOf j]?=some (encodeTuple [x,path]) ∧ F x=y

noncomputable def flag (p : Prop) : Bool := @decide p (Classical.propDecidable p)
theorem extracted (q : Params) (L : ℕ) (j : Fin (HORSTManyPaths.n q)) (P : W → Finset (Fin (HORSTManyPaths.n q)))
    (E : Machine) (encode : ∀ m,E.run m=PMF.pure (mask (P m))) (F : W → W) (y : W) (mu : PMF W) :
    (mu.map (fun w => flag (good q L j P F y w))) true ≤
    ((mu.bind (HORSTPlantedExtract.extractor q L j.val E).run).map (fun x=>flag (F x=y))) true := by
  classical
  rw [PMF.map_bind,←PMF.bind_pure_comp]
  simp only [PMF.bind_apply];apply tsum_le_tsum;intro w
  apply mul_le_mul_of_nonneg_left _ zero_le
  by_cases h : good q L j P F y w
  · obtain ⟨m,ss,x,path,rfl,hj,hw,hl,before,after,hx,hp,atSlot,pre⟩:=h
    rw [HORSTPlantedExtract.preimage q L j E m (P m) hj ss hw hl (encode m) before after x path hx hp atSlot,PMF.pure_map]
    simp [flag,pre] <;> split <;> simp
  · simp [Function.comp_def,flag,h]

theorem advantage (a : Config) (j : Position.Idx a) (q : Params) (B L k b : ℕ) (src key : W) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (P : W → Finset (Fin (HORSTManyPaths.n q))) (enc : ∀ m,E.run m=PMF.pure (mask (P m)))
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    (y : W) (hy : y.length=a.p.outLen) :
    ((views a j q f (fun m => mask (P m)) Ask Forge y).map
      (fun w=>flag (good q L (slotIndex a q depth j) P a.f y w))) true ≤
    (((inverter a j q B L k b src key H E Ask Forge).run y).map (fun x=>flag (a.f x=y))) true := by
  rw [inverter,Machine.run_andThenLin,simulation a j q B k b src key H E Ask Forge depth bits item ht f hf call
    (fun m=>mask (P m)) (fun m=>⟨enc m,by simp [mask]⟩) time budget y hy]
  exact extracted q L (slotIndex a q depth j) P E enc a.f y _
end Foundations.HORSTRawInversion
