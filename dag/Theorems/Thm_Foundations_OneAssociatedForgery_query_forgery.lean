import Definitions.Def_Foundations_OneAssociatedForgery

open Foundations
open SigabaNeo OneAssociatedCandidate
open Foundations.OneAssociatedForgery

theorem Foundations.OneAssociatedForgery.query_forgery (p : OneAssociatedGame.Params) (E : Impl Cipher.sig)
    (M : Impl MAC.sig) (k : W × W) (rs : List Entry) (r : Entry)
    (hm : MAC.IsMsg p.mac (signed r).1) :
    queryWin p E M k rs (cipher r) ≤
      MAC.forgeryWins p.mac M k.2 (rs.reverse.map signed) (word (signed r)) true := by
  sorry
