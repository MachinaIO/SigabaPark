import Definitions.Def_Foundations_OPRFOneMoreTargetDriver

open Foundations Foundations.OPRFOneMoreTargetDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open OPRFOneMoreTapeView OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G ROM.Word) (R : BLSRecognition.Message C.group)
    (B m n w ell T : ℕ) (A : Machine 3) (x : ROM.Word) (U : PMF G) (power : G → G) :
    let O := ROMStatefulDriver.host (plan C R B m n w ell) w (OPRFOneMoreNativePorts.oracle C U power)
    (target C R B m n w ell T A).runWith (OPRFOneMoreNativePorts.oracle C U power) x {} =
      ((OPRFOneMorePrefetchDriver.calls O A.time (store C [] {} [],{})).bind (fun st =>
        (OPRFOneMoreTerminalTape.machine A T).runWith (fun q => O (q.1.castSucc,q.2)) x st)).map (fun r => (r.1,r.2.2)) := by
  exact Foundations.OPRFOneMoreTargetDriver.clocked C R B m n w ell T A x U power
