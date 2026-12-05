import Definitions.Def_Foundations_RSAFDHRuntimeCache

open Foundations RSAFDHRuntimeCache
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM Turing
open FSCacheTape IDHostCircuit FDHRuntimeWires MerkleBounds

/-- A native RSA cache call returns and remembers the first correlated challenge row, preserving earlier rows and empty timeout entries on repeated queries. -/
theorem solution (w e b fuel N y m n B : ℕ) (mark : Bool) (T : Table) (x : Word)
    (hn : 1<N) (hw : N<2^w) (hy : y<N) (hb : b<N)
    (hm : T.length≤ m) (hx : x.length≤n) (hc : (RSAFDHLiveRow.machine w e b fuel mark).time≤n)
    (ht : (wire T).length≤n) (hv : ∀ v,T.lookup x=some v → v.length≤n)
    (fit : (encodeTuple [RSABlinderTrial.input w N y,x,wire T]).length≤B) :
    (memo (RSAFDHLiveRow.machine w e b fuel mark) m n B).run (encodeTuple [RSABlinderTrial.input w N y,x,wire T]) =
      ((RSARevealRetryMachine.machine w e b fuel).run (RSARevealTableMachine.argWord w N y mark)).map
        (fun r => update T x (RSAFDHLiveRow.row w e N y mark r)) := by
  exact RSAFDHRuntimeCache.rsa w e b fuel N y m n B mark T x hn hw hy hb hm hx hc ht hv fit
