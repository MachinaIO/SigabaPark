import Definitions.Def_Foundations_MACChallengeIDTerminalGame

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDFinishPrimitive (Saved)
open VerificationReplay (Signed)
open MACChallengeIDTerminalGame

theorem solution (p : MAC.Params) (J : Impl MAC.sig) (cut : ℕ) (A : Machine 2) :
    MAC.vqExp p J (adv p J cut A) =
      (uniformWord p.keyLen).bind fun k =>
        (A.runWith (MACChallengeIDCachedMachine.oracle (MAC.vqOracle p J k) cut)
          (MAC.paramsWord p) ([],[],false)).bind fun r =>
          (MAC.vqOracle p J k (1,r.1) r.2.2).map fun y => y.2.2 := by
  exact MACChallengeIDTerminalGame.experiment p J cut A
