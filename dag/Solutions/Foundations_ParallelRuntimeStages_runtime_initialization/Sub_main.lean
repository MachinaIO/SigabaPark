import Definitions.Def_Foundations_ParallelRuntimeStages

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)
open Foundations.ParallelRuntimeStages

theorem solution {n : ℕ} (d C : ℕ) (hd : 0<d) (xs : List W) (width : ∀ x∈xs,x.length=d)
    (fit : xs.flatten.length≤C) (hn : n≤C) (pos : 0<C) :
    (first (n:=n) d C).run xs.flatten=PMF.pure (state (0:Block n) xs) := by
  exact Foundations.ParallelRuntimeStages.initial d C hd xs width fit hn pos
