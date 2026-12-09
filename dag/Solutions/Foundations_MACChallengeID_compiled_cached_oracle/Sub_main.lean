import Definitions.Def_Foundations_MACChallengeIDCachedMachine

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open MACChallengeIDLocalJournalTape (Log)
open VerificationDenyTape (history pair)
open MACChallengeIDCachedOracle (signing verifying)
open MACChallengeIDOraclePackets (mode)
open MACChallengeIDCachedMachine

theorem solution {U : Type} (O : Fin 2 × W → StateT U PMF W) (A : Machine 2) (L cut : ℕ)
    (bounded : ∀ q u,∀ r∈(O (0,q) u).support,r.1.length≤L) (x : W) (u : U) :
    (machine A L cut).runWith O x u = (A.runWith (oracle O cut) x ([],u)).map (fun r => (r.1,r.2.2)) := by
  exact MACChallengeIDCachedMachine.run O A L cut bounded x u
