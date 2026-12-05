import Definitions.Def_Foundations_FSElGamalResponse

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalResponse Foundations.ROM Foundations.DLog Foundations.SigmaProtocol Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q) (u : Word) (v : Schnorr.Stmt P) (e t c z : Word) (xs : List Word)
    (hc : IsChal p c) (acc : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (mem : packet ((Schnorr.rel P).encY v) e t z ∈ xs) :
    select P u (address u ((Schnorr.rel P).encY v) e t) c xs=some z := by
  exact FSElGamalResponse.selects P hv p coins cap u v e t c z xs hc acc mem
