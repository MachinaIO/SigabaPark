import Definitions.Def_Foundations_FSElGamalUnqueried

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalUnqueried Foundations.ROM Foundations.DLog Foundations.SigmaProtocol Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q) (v : Schnorr.Stmt P) (t z : Word) (ne : (v.val : ZMod P.p)≠1) :
    (uniformWord p.chalLen).toOuterMeasure {c | IsChal p c ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z} ≤ 1/2^p.chalLen := by
  exact FSElGamalUnqueried.rare P hv p coins cap v t z ne
