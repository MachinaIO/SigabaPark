import Definitions.Def_Foundations_SigmaActiveReplayBudget

open Classical
open Foundations
open SigabaNeo Cslib Turing StopSim SigmaNativeProbeCapture SigmaNativeFinalResume
open Foundations.SigmaActiveReplayBudget

/-- A successful snapshot stores a suffix of the very same private tape. Probing and two continuations together consume at most twice the original source clock; this counts transitions of the original adversary. -/
theorem solution (A : Machine 5) (x : (List Bool)) (O : Fin 2 × (List Bool) → StateT (List (Option (List Bool))) PMF (List Bool))
    (s : Saved A) (atBegin : some s∈(sampled A x O).support) :
    ∃ bits pre : (List Bool), bits∈(uniformWord A.time).support ∧ bits=pre++s.bits ∧
      pre≠[] ∧ pre.length+2*s.bits.length≤2*A.time := by
  exact Foundations.SigmaActiveReplayBudget.twice A x O s atBegin
