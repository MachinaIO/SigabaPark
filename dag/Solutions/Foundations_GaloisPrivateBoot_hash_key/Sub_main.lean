import Definitions.Def_Foundations_GaloisPrivateBoot

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace GGMHM GlueP ElGamalM
open GaloisRuntimeStream (W)
open GaloisReservedFetch (zero)
open Foundations.GaloisPrivateBoot

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (T : ℕ) (x : W) (M : Machine) (hp hn)
    (q k : W) (hq : q.length≤T) (hk : k.length≤128) :
    Relay.FwdRuns O (port T x M hp hn) (Inline.layout q [] k)
      (fun u => (O (0,zero) u).map fun z => (Inline.layout q x (z.1.take 128),z.2)) := by
  exact GaloisPrivateBoot.transaction O T x M hp hn q k hq hk
