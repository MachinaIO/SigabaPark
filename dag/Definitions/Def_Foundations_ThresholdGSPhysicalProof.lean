import Definitions.Def_Foundations_ThresholdGSReportExecution

/-! # Exact native Chaum–Pedersen kernel in the physical report loop
On a valid encoded statement the row processor emits a canonical reply-state
pair. Thus the total pair decoder used by the physical loop implements the
same programmable oracle transition as the corrected share simulator. -/
namespace Foundations.ThresholdGSPhysicalProof
open SigabaNeo Cslib ROM DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open ThresholdGSProofStore ThresholdGSFlatProofPort Cascade.PacketChain ThresholdGSReportExecution
open scoped ENNReal

theorem physical (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (y : (rel P hv).Y) (s : ROM.State) (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY y).length≤n) (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (encodeTuple [[],stateWord s,label P hv y]).length≤B) :
    step (ThresholdGSFlatProofPort.stage P hv p t B n).M (stateWord s) (groupWord P hv y.2.1)
      (groupWord P hv y.1,groupWord P hv y.2.2) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map (fun r => (r.1,stateWord r.2)) := by
  apply OPRFOneMorePairResult.exact
  apply pure_chain _ _ _ _ (unpack_run B [] (stateWord s) _ _ _ hi)
  intro fit
  apply pure_chain _ _ _ _ (nest_run _ (SigmaProtocol.paramsWord (rel P hv) p) _ _ _ _ fit)
  intro fit
  apply pure_chain _ _ _ _ (ThresholdGSShareProofRoutes.request_run _ _ _ _ fit)
  exact fun cap => ThresholdGSShareProofMachine.run P hv p t _ n y s hw hy hl hc cap

theorem rounded (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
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
  intro y
  rw [physical P hv p t B n y s hw hy hl hc hi]
  exact (ThresholdGSChaumPedersenLoss.one P hv p t hc ht b a s).symm.map _

end Foundations.ThresholdGSPhysicalProof
