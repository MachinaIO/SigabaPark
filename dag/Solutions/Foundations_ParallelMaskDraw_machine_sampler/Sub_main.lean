import Definitions.Def_Foundations_ParallelMaskDraw

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open BonehBoyen.Sampler (machine shape width setup costBound cost)
open HashComposeMachineView (W)
open Foundations.ParallelMaskDraw

theorem solution {p : ℕ} [Fact p.Prime] (t n : ℕ) (x : W) (hx : x.length≤n) (K : ZMod p → PMF Bool) :
    (machine p t n).cost≤costBound p t n ∧
    ((machine p t n).run x).bind (resume K)=ParallelSessionMask.sample t K := by
  exact Foundations.ParallelMaskDraw.law t n x hx K
