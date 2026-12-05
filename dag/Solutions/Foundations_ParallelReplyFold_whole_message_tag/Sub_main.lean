import Definitions.Def_Foundations_ParallelReplyFold

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)
open Foundations.ParallelReplyFold

theorem solution {n : ℕ} (hn : 0<n) (L C : ℕ) (E : Machine) (g : Block n → Block n)
    (outer : ∀ x,E.run (PRF.funWord x)=PMF.pure (PRF.funWord (g x))) (ys : List (Block n)) (q : W)
    (fit : (ys.flatMap PRF.funWord).length≤C) (hq : q.length≤C) (limit : ys.length≤L) :
    (machine n L C E).run (encodeTuple [ys.flatMap PRF.funWord,q])=PMF.pure (PRF.funWord (g ys.sum)) := by
  exact Foundations.ParallelReplyFold.tag hn L C E g outer ys q fit hq limit
