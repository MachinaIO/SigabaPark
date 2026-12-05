import Definitions.Def_Foundations_MACChallengeIDCachedCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM ElGamalM
open MACChallengeIDCachedMachine (machine ports budget)
open MACChallengeIDOraclePackets (wire recordP checked)
open MACChallengeIDCachedOracle (signing verifying cap finish)
open MACChallengeIDCachedCost

theorem Foundations.MACChallengeID.compiled_cached_oracle_cost (A : Machine 2) (L cut : ℕ) :
    (machine A L cut).cost≤HashSignS.factK 2 2 (3^21+1)*(L+2+4*bound A.time L cut)^20*A.cost := by
  sorry
