import Definitions.Def_Foundations_NoncePadCandidatePort

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open NonceWordFilter (Signed W)
open NoncePadCandidate (program flags fresh history)
open NoncePadTerminal (packet)
open Foundations.NoncePadCandidatePort

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : NonceMAC.Params) (T N B C : ℕ)
    (q : W) (s : Signed) (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (hc : q.length≤C) (hl : (history s).length≤C) :
    Relay.FwdRuns O (routine p T N B C) (Inline.layout (m:=3) q [] (history s))
      (fun u => PMF.pure (Inline.layout q (if fresh p q s then encBit false else []) (history s),u)) := by
  exact Foundations.NoncePadCandidatePort.native O p T N B C q s hq hs hb hc hl
