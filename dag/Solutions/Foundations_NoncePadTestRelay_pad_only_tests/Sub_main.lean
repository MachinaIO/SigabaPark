import Definitions.Def_Foundations_NoncePadTestRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open NoncePadTestPacket (before request compare)
open Foundations.NoncePadTestRelay

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1)
    (pad : Fin 1 × W → StateT Unit PMF W) (x : W) :
    (machine p f h eps H A).runWith pad x ()=(uniformWord h).bind fun k =>
      (A.runWith (oracle A f.outLen (CWR.ORf p f h eps H pad)) [] (some k,())).map fun z => (z.1,z.2.2) := by
  exact Foundations.NoncePadTestRelay.sampled p f h eps H A pad x
