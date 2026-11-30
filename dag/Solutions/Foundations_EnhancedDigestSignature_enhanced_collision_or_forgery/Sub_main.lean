import Definitions.Def_Foundations_EnhancedDigestSignature

open Foundations Foundations.EnhancedDigestSignature SigabaNeo


theorem solution (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (pk r m m' : W) (σ : W × W) (hne : m ≠ m') (hv : [true] ∈ (verify p s H pk m' σ).support) :
    (H r m ≠ H σ.1 m' ∧ [true] ∈ (Signature.verify p s pk (H σ.1 m') σ.2).support) ∨
    ((r,m) ≠ (σ.1,m') ∧ H r m = H σ.1 m') := by
  exact Foundations.EnhancedDigestSignature.forgery p s H pk r m m' σ hne hv
