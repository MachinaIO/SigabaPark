import Definitions.Def_Foundations_IDNativeForkGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.WithOracle
/-! # Physical saved-coin controller for the named-verifier replay
With the private tape loaded, one deterministic transition table executes
either pass. Each source step takes two transitions; one final step halts. -/
namespace Foundations.IDReplayController
open Cslib SigabaNeo Turing MultiTapeTM MultiTapePTM MultiTapePTM.ReplayWithOracle MultiTapeMachine.AuxiliaryTape IDNamedFork
def controller (A : Machine 1) := A.machine.replayWithOracle
def prepared (A : Machine 1) (input bits : W) :=
  config (A.machine.initialConfig input) (tapeOfList bits) 0 (none : Option Bool)
def program (A : Machine 1) (h : ℕ) (input bits : W) :=
  (controller A).runFrom (pure false) (ask h) (2*bits.length+1) (prepared A input bits)
theorem replay (A : Machine 1) (h : ℕ) (input bits : W) :
    program A h input bits=IDNamedFork.program A h input bits := by
  have eq := run_coins A.machine (ask h) (A.machine.initialConfig input) bits (tapeOfList bits) 0
    (fun i hi => by simp [tapeOfList]) (by simp [tapeOfList])
  unfold program controller prepared MultiTapePTM.runFrom IDNamedFork.program MultiTapePTM.runCoins MultiTapePTM.runFromCoins
  rw [eq,Functor.map_map]
  rfl
def evaluate {r h : ℕ} (A : Machine 1) (input bits : W) (v : Fin r → C h) :=
  OracleComp.runWithAnswers (fun _ => false) (program A h input bits) (List.ofFn v)
theorem log_eq {r h : ℕ} (A : Machine 1) (input bits : W) (v : Fin r → C h) :
    evaluate A input bits v=IDNamedFork.evaluate A input bits v := by rw [evaluate,replay];rfl
noncomputable def pass {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (J : Impl SigmaProtocol.sig) (A : Machine 1) (s : R.Y × W × W) (v : Fin r → C p.chalLen) :=
  IDNativeForkGame.judge R p J s.1 v (evaluate A s.2.1 s.2.2 v)
theorem security {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialSound R p J) (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen ≤ ((Probability.Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal := by
  have eq : pass (r:=r) R p J A=IDNamedFork.pass R p J A := by funext s v;unfold pass;rw [log_eq];rfl
  rw [eq]
  exact IDNativeForkGame.security R p J hs A views
end Foundations.IDReplayController
