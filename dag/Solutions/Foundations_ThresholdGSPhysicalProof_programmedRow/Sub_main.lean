import Definitions.Def_Foundations_ThresholdGSPhysicalProof

open Foundations Foundations.ThresholdGSPhysicalProof
open SigabaNeo Cslib ROM DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open ThresholdGSProofStore ThresholdGSFlatProofPort Cascade.PacketChain ThresholdGSReportExecution
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (b a : ZMod P.q) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY (ThresholdGSChaumPedersenLoss.statement b a)).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t)
    (hi : (encodeTuple [[],stateWord s,label P hv (ThresholdGSChaumPedersenLoss.statement b a)]).length≤B) :
    let y : (rel P hv).Y := ThresholdGSChaumPedersenLoss.statement b a
    Probability.CloseTo (step (ThresholdGSFlatProofPort.stage P hv p t B n).M (stateWord s) (groupWord P hv y.2.1)
      (groupWord P hv y.1,groupWord P hv y.2.2))
      ((real p (implementation P p t) ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ a y s ((rel P hv).encY y)).map
        (fun r => (r.1,stateWord r.2)))
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  exact Foundations.ThresholdGSPhysicalProof.rounded P hv p t B n b a s hw hy hl hc ht hi
