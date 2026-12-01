import Definitions.Def_Foundations_NoncePadDuplexMachine

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib NonceWordFilter
open NoncePadDuplexWire (request pre post code)
open Foundations.NoncePadDuplexMachine

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let L := f.outLen
    let M := pre (width A L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (check A L).time M.time L*
        (ParallelReplyRelay.factor (post (cap A L)) A.time L*A.cost)) := by
  exact Foundations.NoncePadDuplexMachine.cost p f h eps H A
