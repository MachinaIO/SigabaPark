import Definitions.Def_Foundations_ParallelRuntimeSession

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelMACGame (Msg)
open ParallelMessageTag (address)
open ParallelRuntimeTag (packet)
open Foundations.ParallelRuntimeSession

theorem solution {p L : ℕ} [Fact p.Prime] (t w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (H E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (hashLaw : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y))))
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (a : Tree (Msg p L) (Block n)) :
    let draw := BonehBoyen.Sampler.machine p t 0
    let game := (draw.run []).bind (ParallelMaskDraw.resume fun k => play w n index k H E a)
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).map fun k =>
      (transcript (g ∘ ParallelMACGame.hash (f ∘ address w index k)) a).1
    draw.cost≤BonehBoyen.Sampler.costBound p t 0 ∧
      |prob game (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  exact Foundations.ParallelRuntimeSession.sampling t w n hw room index H E f g hashLaw outer a
