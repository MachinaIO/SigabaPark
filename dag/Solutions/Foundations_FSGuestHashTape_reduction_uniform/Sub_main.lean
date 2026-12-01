import Definitions.Def_Foundations_FSGuestHashTape

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSReplayPass FSGuestSigningTape
open GGM GGMHM Cascade.RedLookup
open Foundations.FSGuestHashTape

local instance : BEq ROM.Word := instBEqOfDecidableEq

theorem solution  {p : SigmaProtocol.Params} (ps : Signature.Params) (cap : ℕ) (d : Challenge p)
    (s : Cache p) (cs : List (Challenge p)) (ls : List Word) (q : Word) (ok : q.length≤cap) (m E : ℕ)
    (len : s.table.length≤m) (entries : ∀ e∈FSGuestHashTape.rows s,EntOK E e)
    (fits : EntOK E (q,FSGuestHashTape.payload (p:=p) (cs.headD d,some s.count))) :
    let fallback := FSGuestHashTape.payload (p:=p) (cs.headD d,some s.count)
    let r := FSGuestTransition.step p ps cap d (1,q) (s,cs,ls)
    let index := ((s.table.lookup q).getD (cs.headD d,some s.count)).2
    (BLSCacheMachine.machine E m (BLSCacheMachine.room E m)).run (BLSCacheMachine.input q (FSGuestHashTape.rows s) fallback)=
      PMF.pure (encodeTuple [[index.isSome],encodeTuple [r.1,List.replicate (index.getD 0) true],FSGuestSigningTape.table r.2.1]) := by
  apply FSGuestHashTape.install <;> assumption
