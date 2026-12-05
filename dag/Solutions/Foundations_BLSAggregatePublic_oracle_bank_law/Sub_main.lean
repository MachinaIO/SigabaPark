import Definitions.Def_Foundations_BLSAggregatePublic

open Foundations SigabaNeo Cslib ROM Pairing BLSRecognition BLSGroupROM BLSAggregateROM BLSAggregatePublic

theorem solution {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
    (code : I ↪ Word) (K : Subgroup P) (R : Message code) (pop : Bool) (Q t L N B : ℕ)
    (pk : Key P) (a b : Scalar P) (w x : Word) (s : S (I:=I) P) (o : Fin (if pop then 3 else 2))
    (bound : ∀ i,(code i).length≤L) (hn : s.2.length<N)
    (h : (encodeTuple [w,enc P code a b pk x Q s]).length≤B) :
    (port P code K R pop Q t L N B o).run (encodeTuple [w,enc P code a b pk x Q s]) =
      (oracle P code pop Q t pk a b (o,w) s).map (fun z => encodeTuple [z.1,enc P code a b pk x Q z.2]) := by
  exact BLSAggregatePublic.run P code K R pop Q t L N B pk a b w x s o bound hn h
