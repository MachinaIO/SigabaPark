import Definitions.Def_Foundations_NoncePadDuplexMachine

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib NonceWordFilter
open NoncePadDuplexWire (request pre post code)
open Foundations.NoncePadDuplexMachine

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1)
    (pad : Fin 1 × W → StateT Unit PMF W) (x : W) :
    (machine p f h eps H A).runWith pad x ()=(uniformWord h).bind fun k =>
      (A.runWith (oracle A f.outLen (CWR.ORf p f h eps H pad)) [] (some k,())).map fun z => (z.1,z.2.2) := by
  exact Foundations.NoncePadDuplexMachine.sampled p f h eps H A pad x
