import Definitions.Def_Foundations_FiatShamirROMSound
import Definitions.Def_Foundations_Impl_ChaumPedersen_Machines

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid)
    (p : SigmaProtocol.Params) (t cap : ℕ) (hc : 2^p.chalLen ≤ P.q)
    (ht : P.q * 2^p.secBits ≤ 2^t) (A : Machine 1) (input : ROM.Word) :
    let I := ChaumPedersen.implementation P p t
    let R := ChaumPedersen.rel P hv
    let h : ROM.Params := ⟨cap,p.chalLen⟩
    SigmaProtocol.cost I ≤ ChaumPedersen.costC * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
    (FiatShamirROMSound.execution h A input).toOuterMeasure {r | FiatShamirROMSound.forgery h R p I r.1}
      ≤ (A.time+1 : ℕ) * ((1 : ℝ≥0∞)/2^p.chalLen) := by
  exact ⟨ChaumPedersen.cost_bound P p t hv, FiatShamirROMSound.sound_bound _ _ _ _ rfl
    (ChaumPedersen.properties P hv p t _ hc ht (ChaumPedersen.laws P p t hv hc)).2.1 A input⟩
