import Definitions.Def_Foundations_FSOnlineProbe

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GlueP GGMHM
open FSCacheTape
open Foundations.FSOnlineProbe

theorem Foundations.FSOnlineProbe.reduction_uniform  (h : ROM.Params) (m n : ℕ) (s : ROM.State) (x : Word) (hm : s.table.length≤m)
    (hx : x.length≤n) (ht : (wire s.table).length≤n) :
    (FSOnlineProbe.machine h.maxInput m n).run (encodeTuple [x,wire s.table])=PMF.pure [FSHistorySound.fresh h (0,x) s] := by sorry
