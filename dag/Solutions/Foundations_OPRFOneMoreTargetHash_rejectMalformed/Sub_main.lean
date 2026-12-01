import Definitions.Def_Foundations_OPRFOneMoreTargetHash

open Foundations Foundations.OPRFOneMoreTargetHash
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreFirstCache OPRFOneMoreCacheTapes OPRFOneMoreOutputTape FSCacheTape
open Cascade.PacketChain Cascade.PacketRoute OPRFOneMoreNativePorts
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (q st : Word) (l : Ledger G) (bad : decode C 1 q=none)
    (hi : (encodeTuple [st,q]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (1,q) (st,l) = PMF.pure ([],st,l) := by
  exact Foundations.OPRFOneMoreTargetHash.malformed C R B m n w ell U power q st l bad hi
