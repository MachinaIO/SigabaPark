import Definitions.Def_Foundations_FSPivotExchange

open Foundations
open Cslib SigabaNeo ROM Turing MultiTapeTM SigmaProtocol FSHVZKPackets FSCacheTape
open Foundations.FSPivotExchange

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (b : Bool) (n : ℕ) (w : Word) (s : ROM.State) (hw : w.length≤n) (ht : (wire s.table).length≤n)
    (ha : ∀ a ∈ (chvzkOracle R p I b (0,w) false).support,a.1.length≤n) :
    FSPivotExchange.transaction R p I b n w s =
      ((stage R p I h true false (0,w) s).bind (exchange R p I b false)).map
        (fun a => (encodeTuple [a.1,wire a.2.1.table],a.2.2)) := by
  apply FSPivotExchange.law <;> assumption
