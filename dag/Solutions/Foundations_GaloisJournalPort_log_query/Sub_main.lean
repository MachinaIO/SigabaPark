import Definitions.Def_Foundations_GaloisJournalPort

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisJournalJob (needle delta)
open Foundations.GaloisJournalPort

theorem solution {σ : Type} (a : Params) (O : Fin 2 × W → StateT σ PMF W) (o : Fin 2) (q : W)
    (n : ℕ) (xs : List W) (hq : q.length≤a.T) (hs : Inv a n xs) :
    Relay.FwdRuns O (a.port o) (Inline.layout q [] (encodeTuple xs)) (fun u =>
      (joint a O (o,q) (xs,u)).map fun z => (Inline.layout q z.1 (encodeTuple z.2.1),z.2.2)) := by
  exact GaloisJournalPort.transaction a O o q n xs hq hs
