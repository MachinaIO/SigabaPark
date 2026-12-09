import Definitions.Def_Foundations_RandomizedDigestSign

/-! # Enhanced-TCR compression of one-time signatures

Boneh–Shoup §14.1.1, pp. 585–586. Here only the digest is signed. A forgery
can use a different salt from the honest signature, so the second outcome
of extraction is an enhanced-TCR collision across two keyed inputs. -/
namespace Foundations.EnhancedDigestSignature
open SigabaNeo Cslib
abbrev W := List Bool

noncomputable def sign (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (k : ℕ) (sk m : W) :=
  (uniformWord k).bind fun r => (Signature.sign p s sk (H r m)).map (r,·)

noncomputable def verify (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (pk m : W) (σ : W × W) := Signature.verify p s pk (H σ.1 m) σ.2

theorem correct (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (k : ℕ) (sk pk m : W) (hc : ∀ r ∈ (uniformWord k).support,
      Signature.verifyLaw p s pk sk (H r m) = PMF.pure [true]) :
    (sign p s H k sk m).bind (verify p s H pk m) = PMF.pure [true] := by
  rw [sign,PMF.bind_bind]
  calc _ = (uniformWord k).bind (fun _ => PMF.pure [true]) := by
             apply Probability.PMF.bind_congr_on_support
             intro r hr
             rw [PMF.bind_map]
             exact hc r hr
       _ = _ := PMF.bind_const _ _

theorem forgery (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (pk r m m' : W) (σ : W × W) (hne : m ≠ m') (hv : [true] ∈ (verify p s H pk m' σ).support) :
    (H r m ≠ H σ.1 m' ∧ [true] ∈ (Signature.verify p s pk (H σ.1 m') σ.2).support) ∨
    ((r,m) ≠ (σ.1,m') ∧ H r m = H σ.1 m') := by
  by_cases hh : H r m = H σ.1 m'
  · exact Or.inr ⟨fun e => hne (congrArg Prod.snd e),hh⟩
  · exact Or.inl ⟨hh,hv⟩

end Foundations.EnhancedDigestSignature
