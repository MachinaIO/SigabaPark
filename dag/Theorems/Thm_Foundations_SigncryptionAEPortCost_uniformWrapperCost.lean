import Definitions.Def_Foundations_SigncryptionAEPortCost

open Foundations SigncryptionAEPortCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open CSM MRoutine EtMR ElGamalM NonceRouteWorkspace ROM SigncryptionAEPorts GGMHM GlueP
open MerkleBounds

/-- For each fixed AE channel interface a single polynomial bounds every selected-pair ROM hybrid wrapper, including all local transition machines, its private store and the client description. -/
theorem Foundations.SigncryptionAEPortCost.uniformWrapperCost (n k : ℕ) : ∃ C d : ℕ,∀ a : Args n k,
    (SigncryptionAEPorts.machine a.route a.M a.S a.L a.A a.input a.init).cost≤C*(width a+1)^d := by sorry
