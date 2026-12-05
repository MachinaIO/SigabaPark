import Definitions.Def_Foundations_OkamotoSampledFork

open Foundations Foundations.OkamotoSampledFork
open SigabaNeo Cslib Cslib.Probability DLog OkamotoActive OkamotoAdaptiveFork SigmaImpersonation
open scoped ENNReal Cslib.Probability.PMF
variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ K P)
variable (A : Attack C (K P) (List Bool) P.q)

theorem solution (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t k : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let ε := (attempt P ι A (OkamotoProbeGame.probe P v p J B) true).toReal
    let δ := loss t B.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ))≤(game P v ι A p J B k true).toReal+δ+loss k 1 P.q := by
  exact Foundations.OkamotoSampledFork.security P v ι A p J B t k laws
