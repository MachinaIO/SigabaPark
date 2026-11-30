import Definitions.Def_Foundations_GuardedPrefixPacket

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open GuardedPrefixHistory (history words bit)
open GuardedPrefixTransition (route pass_law)
open GuardedPrefixTape (W)
open Foundations.GuardedPrefixPacket

theorem solution (B t C : ℕ) :
    (machine B t C).cost ≤ 250000000000 *
      (KM*(8*C+8+4*(8*(C+2)+2)+(prepare C).pcount+2)^2) *
      (KM*(10*C+12+5*(8*(C+2)+2)+(route C).pcount+2)^2) * Carry.onFirstFactor (24*C+24) *
      (KM*(6*C+3+3*(8*(C+1)+2)+(GuardedPrefixHistory.scan B t).pcount+2)^2) := by
  exact Foundations.GuardedPrefixPacket.budget B t C
