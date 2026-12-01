import Definitions.Def_Foundations_HORSTPlantedState

open Foundations Foundations.HORSTPlantedState SigabaNeo Cslib Turing Foundations.MerkleTree Foundations.GeneralLamport.Native
open Foundations.HORSTPlantedLayout (init state)

theorem Foundations.HORSTPlantedState.planted_private_state (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : (List Bool)) (H : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (ht : 0<q.digestLen)
    (f : (List Bool) → (List Bool)) (hf : ∀ z : (List Bool),z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : (List Bool),z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (y : (List Bool)) (hy : y.length=a.p.outLen) :
    (init a j q k b src key H).run y=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).map (state a j q key f y) := by
  sorry
