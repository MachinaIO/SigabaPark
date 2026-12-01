import Definitions.Def_Foundations_OneAssociatedDenialPort

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog HashSignS EtMM EtMR SchnorrIDR GlueP GGMHM ElGamalM MRoutine
open OneAssociatedGame (W Params)
open Foundations.OneAssociatedDenialPort

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (M : Machine) (T S : ℕ) (q : W) (cs : List W)
    (hq : q.length≤T) (hs : cs.length≤1) (cap : (encodeTuple cs).length≤S) :
    Relay.FwdRuns O (handler p M T S) (Inline.layout q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q (OneAssociatedSemantic.deny p q cs) (encodeTuple cs),u)) := by
  exact OneAssociatedDenialPort.runs O p M T S q cs hq hs cap
