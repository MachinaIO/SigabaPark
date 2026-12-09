import Definitions.Def_Foundations_HORSTHonestInversion

open Foundations
open Foundations.HORSTHonestInversion SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native HORSTHonestCoupling HORSTPlantedDriver
open Foundations.HORSTRawInversion (flag good)

theorem solution (a : Config) (j : Position.Idx a) (q : Params) (B L k b : ℕ) (src key : (List Bool)) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : (List Bool) → (List Bool)) (hf : ∀ z : (List Bool),z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : (List Bool),z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (P : (List Bool) → Finset (Fin (HORSTManyPaths.n q))) (enc : ∀ m,E.run m=PMF.pure (mask (P m)))
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    :
    let event := fun y raw=>flag (good q L (slotIndex a q depth j) P a.f y raw)
    ((Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind
      (honest a q j f (fun m=>mask (P m)) Ask Forge event)) true ≤
    ((Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind fun x=>
      let y:=a.f (PRF.funWord x)
      (((inverter a j q B L k b src key H E Ask Forge).run y).map fun z=>flag (a.f z=y))) true := by
  exact Foundations.HORSTHonestInversion.advantage a j q B L k b src key H E Ask Forge depth bits item ht f hf call P enc time budget
