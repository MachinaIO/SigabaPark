import Definitions.Def_Foundations_SigmaActiveSuffix

open Classical
open Foundations
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame SigmaActiveVerdict
open SigmaActiveFrozen (next execute)
open Foundations.SigmaActiveSuffix

/-- Every original verifier request has the same observable effect. Once opened, the slot keeps its commitment and sampled challenge through any later request. -/
theorem solution {X : Type} (d : ID.Params) (I : Impl ID.sig) (vk sk : W) {h : ℕ} (keep : W → W)
    (check : Check h) (G : W → W → W → Prop) (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) (P : OracleComp Raw X) :
    run d I vk sk P SigmaActivePhase.after=(Probability.PMF.uniformOfFintype (Chal h)).map
      (fun c => scored check (execute List.ofFn check c P {}).2) := by
  exact Foundations.SigmaActiveSuffix.fresh d I vk sk keep check G laws law P
