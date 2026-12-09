import Definitions.Def_Foundations_MerkleTreePlantedNode

open Foundations Foundations.MerkleTreePlantedNode IndexedSignatureTree
variable {I K S W C : Type} [DecidableEq I]

theorem solution (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (d Q : ℕ) (log : List (List I × W))
    (hl : log≠[]) (depth : ∀ e∈log,e.1.length=d) (budget : log.length≤Q)
    (m : W) (fresh : ∀ e∈log,e.2≠m) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C)
    (hd : (i::rest).length=d) (ha : check serial verify m (key []).1 (i::rest) cs last) :
    ∃ u j w c, findEdge key serial log m [] (i::rest) cs last = some (u,j,w,c) ∧
      ¬issued key serial log u j w ∧ verify (key u).1 j w c ∧
      ((Finset.univ : Finset (Fin (Q*d))).filter (fun g => g.val=(order log).idxOf u)).card = 1 := by
  exact Foundations.MerkleTreePlantedNode.guessed key serial hinj verify d Q log hl depth budget m fresh i rest cs last hd ha
