import Definitions.Def_Foundations_NoncePadPairDriver

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open NoncePadPairJournal (W)
open Foundations.NoncePadPairDriver

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    NonceMAC.forgeExp m I A=(uniformWord m.keyLen).bind fun k =>
      ((NoncePadPairJournal.machine m A).runWith (NoncePadPairJournal.host m (tag p f h eps H F k)) [] []).map
        (fun z => MAC.Accepts z.1) := by
  exact Foundations.NoncePadPairDriver.game p f h eps H F A
