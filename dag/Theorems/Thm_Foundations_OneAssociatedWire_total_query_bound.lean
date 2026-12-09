import Definitions.Def_Foundations_OneAssociatedWire

open Foundations
open SigabaNeo OneAssociatedCandidate OneAssociatedForgery
open Foundations.OneAssociatedWire

theorem Foundations.OneAssociatedWire.total_query_bound (p : OneAssociatedGame.Params) (E : Impl Cipher.sig) (M : Impl MAC.sig)
    (k : W × W) (rs : List Entry) (q : W) :
    queryWin p E M k rs q ≤ MAC.forgeryWins p.mac M k.2 (rs.reverse.map signed) (candidate q) true +
      ((parse q).elim 0 fun r => if MAC.IsMsg p.mac (signed r).1 then 0 else
        MAC.accepts p.mac M k.2 (signed r).1 r.t true) := by
  sorry
