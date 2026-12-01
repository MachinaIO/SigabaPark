import Definitions.Def_Foundations_RSAFDHRuntimeCache

open Foundations RSAFDHRuntimeCache
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM Turing
open FSCacheTape IDHostCircuit FDHRuntimeWires MerkleBounds

/-- On a fresh runtime coordinate with a permuted multiplier the actual native memoizing RSA row generator times out with probability exactly three quarters to the retry count. -/
theorem solution {N : ℕ} [NeZero N] (l e fuel y m n B : ℕ) (mark : Bool) (T : Table) (x : Word)
    (hl : 0<l) (hn : 1<N) (hw : N<2^(2*l)) (hy : y<N) (hb : RSARevealRange.bound l<N)
    (interval : N≤4*RSARevealRange.bound l) (u : (ZMod N)ˣ) (mult : (u:ZMod N).val=if mark then y else 1)
    (perm : Function.Bijective (RSARevealRange.image e u)) (hm : T.length≤ m) (hx : x.length≤n)
    (hc : (RSAFDHLiveRow.machine (2*l) e (RSARevealRange.bound l) fuel mark).time≤n)
    (ht : (wire T).length≤n) (fresh : T.lookup x=none)
    (fit : (encodeTuple [RSABlinderTrial.input (2*l) N y,x,wire T]).length≤B) :
    prob ((memo (RSAFDHLiveRow.machine (2*l) e (RSARevealRange.bound l) fuel mark) m n B).run
      (encodeTuple [RSABlinderTrial.input (2*l) N y,x,wire T])) (fun o => nth 0 o=[]) = (3/4:ℝ)^fuel := by
  exact RSAFDHRuntimeCache.timeout l e fuel y m n B mark T x hl hn hw hy hb interval u mult perm hm hx hc ht fresh fit
