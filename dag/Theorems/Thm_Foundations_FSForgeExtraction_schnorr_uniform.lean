import Definitions.Def_Foundations_FSForgeExtraction
import Definitions.Def_Foundations_FiatShamirROMSchnorr

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FSForgeExtraction.schnorr_uniform (P : DLog.ZpParams) (hv : P.Valid) (ps : Signature.Params) (p : SigmaProtocol.Params)
    (t Q k : ℕ) (hc : 2^p.chalLen ≤ P.q) (ht : P.q*2^p.secBits ≤ 2^t)
    (J : ROMSignature.Implementation) (K : PMF ((Schnorr.rel P).X × (Schnorr.rel P).Y))
    (sk : (Schnorr.rel P).X × (Schnorr.rel P).Y → ROM.Word)
    (kg : FiatShamirROMSigning.KeyLaw ⟨FiatShamirROMSchnorr.cap P ps,p.chalLen⟩ ps J K sk)
    (sign : FiatShamirROMSigning.SignLaw p (SchnorrM.SchnorrImpl.impl P p t)
      ⟨FiatShamirROMSchnorr.cap P ps,p.chalLen⟩ ps J K sk)
    (valid : ∀ xy ∈ K.support, (Schnorr.rel P).rel xy.1 xy.2)
    (ver : ∀ xy ∈ K.support, FSForgeExtraction.VerifyLaw ps p (SchnorrM.SchnorrImpl.impl P p t)
      xy.2 (FiatShamirROMSchnorr.cap P ps) J) (A : Machine 2)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FiatShamirROMProgramming.proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k) :
    let I := SchnorrM.SchnorrImpl.impl P p t
    let cap := FiatShamirROMSchnorr.cap P ps
    SigmaProtocol.cost I ≤ SchnorrM.SchnorrImpl.costC*(P.width+t+p.secBits+p.chalLen+1)^4 ∧
    (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A).toOuterMeasure {o | Signature.Wins ps o} ≤
      (∑' xy, K xy * ENNReal.ofReal ((A.time+1 : ℕ)/(2:ℝ)^p.chalLen +
        Real.sqrt ((A.time+1 : ℕ)*(FSForgeExtraction.extracted ps p I xy.2 cap A).toReal))) +
      k*(Q*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by sorry
