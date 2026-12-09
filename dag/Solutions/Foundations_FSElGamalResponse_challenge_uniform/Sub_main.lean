import Definitions.Def_Foundations_FSElGamalResponse

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalResponse Foundations.ROM Foundations.DLog Foundations.SigmaProtocol Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q) (u : Word) (v v' : Schnorr.Stmt P) (e t z e' t' z' c : Word)
    (hc : IsChal p c)
    (first : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (second : Accepting (R:=Schnorr.rel P) p (impl P p coins) v' t' c z')
    (legal : packet ((Schnorr.rel P).encY v) e t z ≠ packet ((Schnorr.rel P).encY v') e' t' z') :
    address u ((Schnorr.rel P).encY v) e t ≠ address u ((Schnorr.rel P).encY v') e' t' := by
  exact FSElGamalResponse.different_point P hv p coins cap u v v' e t z e' t' z' c hc first second legal
