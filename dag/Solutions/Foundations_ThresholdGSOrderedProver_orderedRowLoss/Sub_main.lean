import Definitions.Def_Foundations_ThresholdGSOrderedProver

open Foundations Foundations.ThresholdGSOrderedProver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore ThresholdGSReportExecution
open scoped ENNReal
open Cslib.Crypto.Protocols.SecretSharing ROMStatefulDriver
variable {N m : ℕ}

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (b a : ZMod P.q) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY (ThresholdGSChaumPedersenLoss.statement b a)).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t)
    (hi : (encodeTuple [[],stateWord s,rowWord P hv (ThresholdGSChaumPedersenLoss.statement b a)]).length≤B) :
    let y : (rel P hv).Y := ThresholdGSChaumPedersenLoss.statement b a
    Probability.CloseTo (step (ThresholdGSOrderedProver.stage P hv p t B n).M (stateWord s) (groupWord P hv y.1)
      (groupWord P hv y.2.1,groupWord P hv y.2.2))
      ((real p (implementation P p t) ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ a y s ((rel P hv).encY y)).map
        (fun r => (r.1,stateWord r.2)))
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  exact Foundations.ThresholdGSOrderedProver.rounded P hv p t B n b a s hw hy hl hc ht hi
