import Definitions.Def_Foundations_HORSTRawInversion

open Foundations Foundations.HORSTRawInversion SigabaNeo Turing Foundations.MerkleTree Foundations.GeneralLamport.Native
open Foundations.HORSTPlantedDriver (views slotIndex inverter)

theorem solution (a : Config) (j : Position.Idx a) (q : Params) (B L k b : ℕ) (src key : (List Bool)) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : (List Bool) → (List Bool)) (hf : ∀ z : (List Bool),z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : (List Bool),z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (P : (List Bool) → Finset (Fin (HORSTManyPaths.n q))) (enc : ∀ m,E.run m=PMF.pure (mask (P m)))
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    (y : (List Bool)) (hy : y.length=a.p.outLen) :
    ((views a j q f (fun m => mask (P m)) Ask Forge y).map
      (fun w=>flag (good q L (slotIndex a q depth j) P a.f y w))) true ≤
    (((inverter a j q B L k b src key H E Ask Forge).run y).map (fun x=>flag (a.f x=y))) true := by
  exact Foundations.HORSTRawInversion.advantage a j q B L k b src key H E Ask Forge depth bits item ht f hf call P enc time budget y hy
