import Definitions.Def_Foundations_FiatShamirROMSchnorr

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (ps : Signature.Params) (t Q k : ℕ) (hc : 2^p.chalLen ≤ P.q) (ht : P.q*2^p.secBits ≤ 2^t)
    (x : (Schnorr.rel P).X) (y : (Schnorr.rel P).Y) (xy : (Schnorr.rel P).rel x y)
    (A : Machine 2)
    (total : (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,(Schnorr.rel P).encY y])).IsQueryBounded Q)
    (signs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FiatShamirROMProgramming.proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,(Schnorr.rel P).encY y])) k) :
    let I := SchnorrM.SchnorrImpl.impl P p t
    let h : ROM.Params := ⟨FiatShamirROMSchnorr.cap P ps,p.chalLen⟩
    let input := encodeTuple [Signature.paramsWord ps,(Schnorr.rel P).encY y]
    SigmaProtocol.cost I ≤ SchnorrM.SchnorrImpl.costC*(P.width+t+p.secBits+p.chalLen+1)^4 ∧
    Probability.CloseTo (A.runWith (FiatShamirROMSigning.answer p I h ps x y false) input ([],ROM.empty))
      (A.runWith (FiatShamirROMSigning.answer p I h ps x y true) input ([],ROM.empty))
      (k*(Q*FiatShamirROMChaumPedersen.atom P.q t + ((2:ℝ≥0∞)^p.secBits)⁻¹)) := by
  refine ⟨SchnorrM.SchnorrImpl.cost_le p t hv, FiatShamirROMSigning.signing_hybrid p _ _ rfl ps x y xy _ _
    (FiatShamirROMSchnorr.unpredictable P hv p t hc) ?_ (FiatShamirROMSchnorr.fits P hv p ps t hc x y)
    A Q k total signs⟩
  intro c cl event
  exact ((Schnorr.specialSHVZK_of_laws hv ht (SchnorrM.SchnorrImpl.laws p t hv hc)).2 x y xy c cl event).2
