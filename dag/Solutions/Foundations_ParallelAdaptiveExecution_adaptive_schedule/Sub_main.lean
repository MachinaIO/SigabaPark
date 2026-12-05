import Definitions.Def_Foundations_ParallelAdaptiveExecution

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelMACGame (Msg)
open ParallelMessageTag (address)
open Foundations.ParallelAdaptiveExecution

theorem solution {p L : ℕ} [NeZero p] (b : PRF.Params) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (E : Machine) (f : Block b.inLen → Block b.outLen) (g : Block b.outLen → Block b.outLen)
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (a : Tree (Msg p L) (Block b.outLen)) :
    OracleComp.interpret (step b index k E f) a =
      PMF.pure (transcript (g ∘ ParallelMACGame.hash (f ∘ address b.inLen index k)) a).1 := by
  exact Foundations.ParallelAdaptiveExecution.evaluation b index k E f g outer a
