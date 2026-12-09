import Definitions.Def_Foundations_OneAssociatedGatedExchange

open Foundations
open SigabaNeo Tape Tape.Prog Cslib Turing HashSignS EtMM EtMR ElGamalM SchnorrIDR NumberKit GlueP GGMHM MRoutine
open SaltedForwardViews (ready)
open OneAssociatedGame (W)
open OneAssociatedExchange (finish N B)
open Foundations.OneAssociatedGatedExchange

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : OneAssociatedGame.Params)
    (M : Machine) (T lim S : ℕ) (q : W) (cs : List W)
    (no : OneAssociatedSemantic.parse p q cs=none) (hq : q.length≤T) (hs : (encodeTuple cs).length≤S) :
    Relay.FwdRuns O (handler p M T lim S) (Inline.layout q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q [] (encodeTuple cs),u)) := by
  exact OneAssociatedGatedExchange.denied O p M T lim S q cs no hq hs
