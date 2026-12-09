import Definitions.Def_Foundations_FDHROM

open Foundations SigabaNeo Cslib ROM FDHROM

/-- In the random-oracle model, the public images of the simulated preimage table and both query histories have precisely the real joint law for any adaptive signing and hash adversary. This fixed-key simulation has zero statistical loss. -/
theorem solution (h : ROM.Params) (allowed : Word → Bool) (f inv : Word → Word)
    (pres : Winternitz.LenPres h.outLen f) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (A.runWith (simulated h allowed f) input empty).map (Prod.map id (visible f)) =
      A.runWith (real h allowed inv) input empty := by
  have law := Winternitz.map_uniformWord_of_bij pres
    (fun _ _ _ _ eq => inverse.injective eq)
  exact ProbOracleComp.runWith_map_state (simulated h allowed f) (real h allowed inv)
    (visible f) (oneStep h allowed f inv law inverse) (A.machine.runOracle A.time input) empty
