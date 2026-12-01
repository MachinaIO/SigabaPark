import Definitions.Def_Foundations_FSBatchStoppedDecrypt

open Foundations
open Cslib SigabaNeo ROM DLog SigmaProtocol FiatShamirROMParallelCCA FSCCABatchResume
open FSCCAReplayRecords FSCCAPublicFinish FSBatchTraceExecution FSElGamalPublicBatch FSMixedDecrypt Probability
open FSElGamalResponse
open scoped ENNReal
open Foundations.FSBatchStoppedDecrypt

theorem solution (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hv : P.Valid) (n coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (A : Machine 3)
    (keygen : ∀ y∈(ROMPKE.keyGen h pp I empty).support,y.2.table=[])
    (laws : SchemeLaw P h pp I b n A) :
    CloseTo (game h pp I b A (fun _ => decrypt h pp I))
      ((FSCCAPublicFinish.draw h pp I b (FSElGamalResponse.select P) A n).bind
        (FSCCAPublicFinish.simulated h pp I b A (publicBatch P p h coins)))
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))+A.time*(1/2^p.chalLen)) := by
  apply FSBatchStoppedDecrypt.coupled <;> assumption
