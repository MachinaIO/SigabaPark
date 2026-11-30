import Definitions.Def_Foundations_NoncePadCandidatePort

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open NonceWordFilter (Signed W)
open NoncePadCandidate (program flags fresh history)
open NoncePadTerminal (packet)
open Foundations.NoncePadCandidatePort

theorem solution (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (T N B : ℕ)
    (s : Signed) (q : W) (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B) :
    verdict p I k T N B s q=NonceMAC.forgeryWins p I k s q := by
  exact Foundations.NoncePadCandidatePort.game p I k T N B s q hq hs hb
