import Definitions.Def_Foundations_ParallelRuntimeFold

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)
open ParallelRuntimeStages (state next first finish pop_run flags advance)
open Foundations.ParallelRuntimeFold

theorem solution {n : ℕ} (d L : ℕ) (hd : 0<d) (M : Machine) (h : W → Block n)
    (eval : ∀ x,M.run x=PMF.pure (PRF.funWord (h x))) (xs : List W)
    (width : ∀ x∈xs,x.length=d) (limit : xs.length≤L) :
    (machine d n L M).run xs.flatten=PMF.pure (PRF.funWord ((xs.map h).sum)) := by
  exact Foundations.ParallelRuntimeFold.fold d L hd M h eval xs width limit
