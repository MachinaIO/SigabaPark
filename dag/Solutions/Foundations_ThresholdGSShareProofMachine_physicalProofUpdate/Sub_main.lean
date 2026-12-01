import Definitions.Def_Foundations_ThresholdGSShareProofMachine

open Foundations Foundations.ThresholdGSShareProofMachine
open SigabaNeo Cslib ROM DLog ChaumPedersen SigmaProtocol FiatShamirROMProgramming
open Cascade.PacketChain ThresholdGSShareProofRoutes ThresholdGSProofStore

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ) (y : (rel P hv).Y) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n) (hy : ((rel P hv).encY y).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (input (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) s).length≤B) :
    ((stage P p t B n).M.run (input (SigmaProtocol.paramsWord (rel P hv) p) ((rel P hv).encY y) s)) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map packed := by
  exact Foundations.ThresholdGSShareProofMachine.run P hv p t B n y s hw hy hl hc hi
