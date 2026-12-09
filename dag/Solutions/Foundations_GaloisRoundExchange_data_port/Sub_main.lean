import Definitions.Def_Foundations_GaloisRoundExchange

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open Foundations.GaloisRoundExchange

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (bank : Machine) (hp hn)
    (key q : W) (hk : key.length≤128) (hq : q.length≤a.T) :
    Relay.FwdRuns O (a.port bank hp hn) (Inline.layout q [] key)
      (fun u => (O (0,batch a key q) u).bind fun z =>
        (result a key q z.1).map fun w => (Inline.layout q w key,z.2)) := by
  exact GaloisRoundExchange.transaction O a bank hp hn key q hk hq
