import Definitions.Def_Foundations_FSOnlineReply

open Foundations
open Cslib SigabaNeo ROM FiatShamirROMSound FSHistorySound FSCacheTape FSSoundDispatch
open Foundations.FSOnlineReply

theorem Foundations.FSOnlineReply.reduction_uniform (h : ROM.Params) (v : Word → PMF Word) (N n : ℕ) (sel : Bool) (q : Port) (s : St) (good : FSLocalHash.Good h N s.1)
    (hq : q.2.length≤n) (ht : (wire s.1.table).length≤n)
    (hv : ∀ c ∈ (v q.2).support,c.length≤n) :
    FSOnlineReply.answer h v N n sel q s=reply h v sel q s := by sorry
