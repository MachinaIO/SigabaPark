import Definitions.Def_Foundations_NoncePadCandidate

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open NonceWordFilter (W Signed)
open NoncePadTerminal (packet member)
open RejectionAdmission
open Foundations.NoncePadCandidate

theorem solution (p : NonceMAC.Params) (T N B : ℕ) (q : W) (s : Signed) (hq : q.length ≤ T) (hs : s.length ≤ N)
    (hb : ∀ z ∈ s,(packet z).length < B) :
    (program p T N B).run (Inline.layout (m:=3) q [] (history s)) =
      Inline.layout q (if fresh p q s then encBit false else []) (history s) := by
  exact Foundations.NoncePadCandidate.law p T N B q s hq hs hb
