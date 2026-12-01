import Definitions.Def_Foundations_SigmaActiveRealPlay

open Classical
open Foundations
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame
open SigmaActiveVerdict (Check scored)
open Foundations.SigmaActiveRealPlay

/-- Every continuation uses the same exact machine configuration and private bits. The verifier may normalize the commitment when it builds its private state. -/
theorem solution (A : Machine 5) (s : Saved A) (d : ID.Params) (I : Impl ID.sig) (vk sk : W)
    {h : ℕ} (keep : W → W) (check : Check h) (G : W → W → W → Prop)
    (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) :
    SigmaActivePhase.rest A d I vk sk (some s)=(Probability.PMF.uniformOfFintype (Chal h)).map
      (fun c => scored check (play A s List.ofFn check c).1.2) := by
  exact Foundations.SigmaActiveRealPlay.terminal A s d I vk sk keep check G laws law
