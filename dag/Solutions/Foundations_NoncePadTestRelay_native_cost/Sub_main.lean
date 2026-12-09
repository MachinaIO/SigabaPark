import Definitions.Def_Foundations_NoncePadTestRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open NoncePadTestPacket (before request compare)
open Foundations.NoncePadTestRelay

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let L := f.outLen
    let M := request (width A L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (checker A L).time M.time L*
        (ParallelReplyRelay.factor (NoncePadTestPacket.compare (C A L)) A.time L*A.cost)) := by
  exact Foundations.NoncePadTestRelay.cost p f h eps H A
