import Definitions.Def_Foundations_OfflineSignatureTape

open Foundations Foundations.OfflineSignatureTape Cslib SigabaNeo

theorem solution (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ)
    (hp : (Signature.paramsWord p).length ≤ B) :
    (machine p p₁ long one B).cost ≤ bound B (Signature.paramsWord p₁).length
      (one.machine Signature.Alg.keyGen).cost (long.machine Signature.Alg.sign).cost := by
  exact Foundations.OfflineSignatureTape.cost p p₁ long one B hp
