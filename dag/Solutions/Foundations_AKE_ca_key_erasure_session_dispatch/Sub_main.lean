import Definitions.Def_Foundations_AKECAPublicSteps

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle
open AKECAPublicSteps

theorem solution (k : W) (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State)
    (h₀ : q.1≠0) (h₁ : q.1≠1) :
    (step g n q s).map (project k)=step g n q (setKey k s) := by
  exact AKECAPublicSteps.session_step k g n q s h₀ h₁
