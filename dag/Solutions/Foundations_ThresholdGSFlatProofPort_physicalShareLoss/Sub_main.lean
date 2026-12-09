import Definitions.Def_Foundations_ThresholdGSFlatProofPort

open Foundations Foundations.ThresholdGSFlatProofPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (outer : ROM.Word) (b a : ZMod P.q) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY (ThresholdGSChaumPedersenLoss.statement b a)).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t)
    (hi : (encodeTuple [outer,stateWord s,label P hv (ThresholdGSChaumPedersenLoss.statement b a)]).length≤B) :
    let y : (rel P hv).Y := ThresholdGSChaumPedersenLoss.statement b a
    Probability.CloseTo ((real p (implementation P p t) ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ a y s ((rel P hv).encY y)).map
        (fun r => (r.1,stateWord r.2)))
      (ROMProofQueryGame.Simulator.step (stage P hv p t B n).M outer (label P hv y) (stateWord s))
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  exact Foundations.ThresholdGSFlatProofPort.loss P hv p t B n outer b a s hw hy hl hc ht hi
