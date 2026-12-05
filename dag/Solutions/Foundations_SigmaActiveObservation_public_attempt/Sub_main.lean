import Definitions.Def_Foundations_SigmaActiveObservation

open Classical
open Foundations
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume
open SigmaActiveFrozen (next execute)
open Foundations.SigmaActiveObservation

/-- Strict decoding is checked at the verifier interface on all raw commitments and responses, including malformed ones. Sampling one challenge is equivalent to sampling the singleton challenge vector of the book impersonation experiment. -/
theorem solution {h : ℕ} {X Y T Z : Type} (P : SigmaCompose.Protocol (Chal h) X Y T Z)
    (A : Machine 5) (codec : Codec (Chal h) T Z) (enc : codec.enc=List.ofFn)
    (check : Y → W → Chal h → W → Bool) (y : Y) (judge : ∀ t e z,check y t e z=reads P codec y t e z)
    (d : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W) (G : W → W → W → Prop)
    (laws : IDDirectBridge.Laws d I h vk keep G) (law : ∀ t c z,check y t c z=true ↔ G t (List.ofFn c) z) :
    SigmaOrPublicForkEvent.activeWin d I vk sk A =
      (SigmaNativeProbeCapture.sampled A (IDClosedRewind.input d vk) (SigmaActiveRetirement.direct d I sk)).bind
        (fun s => (Probability.PMF.uniformOfFintype (Fin 1 → Chal h)).map
          (fun v => SigmaOrPublicComparison.won P A codec check y s (v 0))) := by
  exact Foundations.SigmaActiveObservation.game P A codec enc check y judge d I vk sk keep G laws law
