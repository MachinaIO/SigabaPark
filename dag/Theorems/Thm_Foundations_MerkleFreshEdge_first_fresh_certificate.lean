import Definitions.Def_Foundations_MerkleFreshEdge

open Foundations Foundations.MerkleFreshEdge SigabaNeo

theorem Foundations.MerkleFreshEdge.first_fresh_certificate (B L : ℕ) (f : W) (xs : List (W × W))
    (fit : ∀ z∈xs,z.1.length≤B ∧ z.2.length≤B)
    (lim : (encodeTuple [encodeTuple (xs.map Prod.fst),encodeTuple (xs.map Prod.snd),f]).length≤L) :
    (finalM B xs.length L).run (encodeTuple [encodeTuple (xs.map Prod.fst),encodeTuple (xs.map Prod.snd),f])=
      PMF.pure (select f xs) := by
  sorry
