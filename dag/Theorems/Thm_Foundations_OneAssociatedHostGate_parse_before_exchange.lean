import Definitions.Def_Foundations_OneAssociatedHostGate

open Foundations
open Cslib Turing SigabaNeo Tape Tape.Prog EtMR EtMM HashSignS SchnorrIDR LamportCanonU
open OneAssociatedGame (W Params)
open Foundations.OneAssociatedHostGate

theorem Foundations.OneAssociatedHostGate.parse_before_exchange (p : Params) (T : ℕ) (q : W) (rs : List W) (hq : q.length≤T) :
    (first p).run (v0 T q (encodeTuple rs))=before (OneAssociatedSemantic.parse p q rs).isSome q (encodeTuple rs) := by
  sorry
