import Definitions.Def_Foundations_HORSTPlantedDriver

open Foundations Foundations.HORSTPlantedDriver SigabaNeo Turing Foundations.MerkleTree Foundations.GeneralLamport.Native

theorem solution (a : Config) (j : Position.Idx a) (q : Params) (B k b : ℕ) (src key : (List Bool)) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : (List Bool) → (List Bool)) (hf : ∀ z : (List Bool),z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : (List Bool),z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (mask : (List Bool) → (List Bool)) (enc : ∀ m,E.run m=PMF.pure (mask m) ∧ (mask m).length=HORSTManyPaths.n q)
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    (y : (List Bool)) (hy : y.length=a.p.outLen) :
    (simulate a j q B k b src key H E Ask Forge).run y=views a j q f mask Ask Forge y := by
  exact Foundations.HORSTPlantedDriver.simulation a j q B k b src key H E Ask Forge depth bits item ht f hf call mask enc time budget y hy
