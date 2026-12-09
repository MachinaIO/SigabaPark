import Definitions.Def_Foundations_FSChallengerRoom

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape.Prog FSHVZKPackets FSCacheTape
open Foundations.FSChallengerRoom

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (b : Bool) (n : ℕ) (w : Word) (s : ROM.State) (hw : w.length≤n) (ht : (wire s.table).length≤n) :
    FSPivotExchange.transaction R p I b (n+limit p I) w s=
      ((stage R p I h true false (0,w) s).bind (exchange R p I b false)).map
        (fun a => (encodeTuple [a.1,wire a.2.1.table],a.2.2)) := by
  apply FSChallengerRoom.exchange_law <;> assumption
