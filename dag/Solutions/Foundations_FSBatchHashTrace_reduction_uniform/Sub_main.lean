import Definitions.Def_Foundations_FSBatchHashTrace

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSMixedDecrypt FSElGamalResponse DLog
open scoped ENNReal
open Foundations.FSBatchHashTrace

theorem solution (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (hv : P.Valid) (coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    {m : ℕ} (pk : Word) (s : ROM.State) (ct : Fin m → Option (FSMixedDecrypt.Cipher P)) :
    (scan h (fun i => (ct i).map (point P pk)) s).toOuterMeasure
      {r | ∃ i,freshWin P p h pk s (ct i) (r.1 i)} ≤ m*(1/2^p.chalLen) := by
  apply FSBatchHashTrace.bound <;> assumption
