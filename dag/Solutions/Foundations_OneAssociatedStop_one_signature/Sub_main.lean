import Definitions.Def_Foundations_OneAssociatedStop

open Foundations
open Cslib SigabaNeo OneAssociatedCandidate OneAssociatedSemantic AuthenticatedRejection
open Foundations.OneAssociatedStop

theorem solution {α : Type} (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (ke : W) (b : Bool)
    (a : P 2 α) (rs : List Entry) (j : ℕ) :
    (select p I ke b a rs j).IsQueryBounded (if rs=[] then 1 else 0) := by
  exact OneAssociatedStop.quota p I ke b a rs j
