import Definitions.Def_Foundations_NoncePadTerminalJob

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open NonceWordFilter (W Signed)
open NoncePadCandidate (fresh history)
open NoncePadTerminal (packet)
open Foundations.NoncePadTerminalJob

theorem solution (p : NonceMAC.Params) (T N B C : ℕ) (k q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (kc : k.length≤C) (qc : q.length≤C) (pc : (NonceMAC.paramsWord p).length≤C) (hc : (history s).length≤C) :
    (machine p T N B C).run (encodeTuple [k,q,history s])=PMF.pure (out p k q s) := by
  exact Foundations.NoncePadTerminalJob.law p T N B C k q s hq hs hb kc qc pc hc
