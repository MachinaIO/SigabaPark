import Definitions.Def_Foundations_OkamotoProbeGame

open SigabaNeo Cslib Foundations
open Foundations.LogFieldShift Foundations.OkamotoProbeGame
open Foundations.OkamotoActive hiding F game
variable (P : ZP) [Fact P.q.Prime] (v : P.Valid)
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ OkamotoProbeGame.F P)
variable (A : Attack C (OkamotoProbeGame.F P) (List Bool) P.q)

/-- In the Okamoto active identification experiment, the actual concurrent probing machine and arithmetic collision machine achieve the rewind and distinct-witness factors. -/
theorem solution (p : SigmaProtocol.Params) (J : F P → Impl SigmaProtocol.sig) (B : Machine 2)
    (wi : ∀ h,SigmaProtocol.WitnessIndependent (Okamoto.rel P v h) p (J h)) :
    let g := (1:F P)
    let μ := (Probability.PMF.uniformOfFintype (F P)).bind (coins g (probe P v p J B))
    let ε := (Probability.Forking.accept μ (SigmaImpersonation.run (protocol ι g) A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(P.q:ℝ))≤(game P v ι A p J B true).toReal := by
  exact Foundations.OkamotoProbeGame.security P v ι A p J B wi
