import Definitions.Def_Foundations_MACChallengeIDCachedGame

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open VerificationDenyTape (pair)
open MACChallengeIDCachedMachine (machine oracle)
open MACChallengeIDOraclePackets (mode)
open MACChallengeIDCachedGame

theorem solution (p : MAC.Params) (J : Impl MAC.sig) (A : Machine 2) (cut : ℕ) :
    MAC.vqExp p J (machine A (J.machine MAC.Alg.sign).time cut) =
      (uniformWord p.keyLen).bind fun k =>
        (A.runWith (oracle (MAC.vqOracle p J k) cut) (MAC.paramsWord p) ([],[],false)).map fun r => r.2.2.2 := by
  exact MACChallengeIDCachedGame.experiment p J A cut
