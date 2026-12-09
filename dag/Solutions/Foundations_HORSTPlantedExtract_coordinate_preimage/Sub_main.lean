import Definitions.Def_Foundations_HORSTPlantedExtract

open Foundations Foundations.HORSTPlantedExtract SigabaNeo Foundations.MerkleTree Foundations.GeneralLamport.Native

theorem solution (q : Params) (L : ℕ) (j : Fin (HORSTManyPaths.n q)) (E : Machine)
    (m : (List Bool)) (S : Finset (Fin (HORSTManyPaths.n q))) (hj : j∈S) (ss : List (List Bool))
    (hw : ∀ x∈ss,x.length=HORSTManyPaths.openingLen q) (hl : ss.length=(ordered S).length)
    (enc : E.run m=PMF.pure (mask S))
    (before : (encodeTuple [m,encodeTuple ss]).length≤L)
    (after : (encodeTuple [mask S,encodeTuple ss]).length≤L)
    (x path : (List Bool)) (hx : x.length=q.itemLen) (hp : path.length=HORSTManyPaths.proofLen q)
    (atSlot : ss[(ordered S).idxOf j]?=some (encodeTuple [x,path])) :
    (extractor q L j.val E).run (encodeTuple [m,encodeTuple ss])=PMF.pure x := by
  exact Foundations.HORSTPlantedExtract.preimage q L j E m S hj ss hw hl enc before after x path hx hp atSlot
