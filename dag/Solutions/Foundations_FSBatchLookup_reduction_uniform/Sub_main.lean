import Definitions.Def_Foundations_FSBatchLookup

open Foundations SigabaNeo Cslib
open Foundations.FSBatchLookup Foundations.ROM Foundations.DLog Foundations.SigmaProtocol Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

theorem solution  (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ)
    (cap : 2^p.chalLen≤P.q) (h : ROM.Params) (hlen : h.outLen=p.chalLen) (s : ROM.State)
    (m : ℕ) (pk : Word) (v : Fin m → Schnorr.Stmt P) (e t z : Fin m → Word) :
    let q := addresses P pk v e t
    (collect h m q s).toOuterMeasure {r | ∃ i, (q i).length≤h.maxInput ∧ s.table.lookup (q i)=none ∧
      ((v i).val : ZMod P.p) ≠ 1 ∧ IsChal p (r i) ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) (r i) (z i)} ≤ m*(1/2^p.chalLen) := by
  exact FSBatchLookup.batch P hv p coins cap h hlen s m pk v e t z
