import Definitions.Def_Foundations_OfflineSignatureTape

open Foundations Foundations.OfflineSignatureTape Cslib SigabaNeo

theorem Foundations.OfflineSignatureTape.offline_machine_cost (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ)
    (hp : (Signature.paramsWord p).length ≤ B) :
    (machine p p₁ long one B).cost ≤ bound B (Signature.paramsWord p₁).length
      (one.machine Signature.Alg.keyGen).cost (long.machine Signature.Alg.sign).cost := by
  sorry
