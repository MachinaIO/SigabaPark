import Definitions.Def_Foundations_ThresholdSigVariants

open Foundations Foundations.ThresholdSigVariants Foundations.Threshold SigabaNeo

theorem Foundations.ThresholdSigVariants.privacy_from_signing_laws (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (μ : PMF (((List Bool) × (List Bool) × (List Bool)) × ((List Bool) × (List Bool))))
    (hf : μ.map Prod.fst=ThresholdSig.keyGen p f) (hs : μ.map Prod.snd=Signature.keyGen ⟨p.secBits,p.msgLens⟩ s)
    (hpair : ∀ k ∈ μ.support, k.1.1=k.2.1 ∧
      ∀ m J, ThresholdSig.IsMsg p m → IsIndexSet p.n p.t J →
        signTogether p f k.1 m J=Signature.sign ⟨p.secBits,p.msgLens⟩ s k.2.2 m) :
    privateAgainst p f s := by
  sorry
