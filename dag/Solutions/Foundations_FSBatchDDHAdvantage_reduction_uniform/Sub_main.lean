import Definitions.Def_Foundations_FSBatchDDHAdvantage

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol DLog FiatShamirROMParallelCCA FSCCAPublicFinish
open FSBatchStoppedDecrypt FSDDHMachine FSDDHExperiment Cslib.Crypto.Game
open scoped ENNReal
open Foundations.FSBatchDDHAdvantage

theorem solution  : ∃ K d : ℕ,∀ (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
    (I : ROMPKE.Implementation) (n coins z k E : ℕ) (A : Machine 3) (M D : Machine) (msgs : Messages P),
    P.Valid → 2^p.chalLen≤P.q → h.outLen=p.chalLen → Ready P M msgs → Fits P z msgs → DLog.ddh.HardAt P k →
    (∀ y∈(ROMPKE.keyGen h pp I empty).support,y.2.table=[]) → (∀ b,SchemeLaw P h pp I b n A) →
    (∀ b,publicOutput P p h pp I coins n A b=FSElGamalDDH.real P msgs (next P D) b) →
    8*(2:ℝ)^k*(loss p h A n).toReal^2≤E →
    IndistBits k (8*(K*(P.width+z+M.cost+D.cost+1)^d)+E)
      ((observed h pp I A false) true).toReal ((observed h pp I A true) true).toReal := by
  apply FSBatchDDHAdvantage.bits <;> assumption
