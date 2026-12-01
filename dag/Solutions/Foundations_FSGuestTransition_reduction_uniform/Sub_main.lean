import Definitions.Def_Foundations_FSGuestTransition

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSReplayPass OracleComp Probability
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open Foundations.FSGuestTransition

theorem solution (p : SigmaProtocol.Params) (ps : Signature.Params) (cap : ℕ) (d : Challenge p) (A : Machine 2) (x bits : Word) (s : ServiceState p) :
    (IDReplayNative.machine A (bound A x)).runWith (fun q s => PMF.pure (FSGuestTransition.step p ps cap d q s))
      (IDPairLoader.outer (bits.take A.time) x) s=
    (IDReplayNative.machine A (bound A x)).runWith (oracle p ps cap d)
      (IDPairLoader.outer (bits.take A.time) x) s := by
  apply FSGuestTransition.law <;> assumption
