import Definitions.Def_Foundations_GraySeedSwitch

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.GraySeedSwitch

theorem Foundations.GraySeedSwitch.adaptive_prefix_bound {M : Type} [Fintype M] [DecidableEq M] {n : ℕ} {K : Type} [Field K]
    (e : Block n ≃+ K) (code : Option M ↪ Fin (2^n) × Block n)
    (zero : ∀ s,GrayAddressCollision.address e s (code none)=0)
    (a : Tree M (Block n)) (Q : ℕ) (cap : ∀ f,(transcript f a).2.length≤Q) :
    let A := fun s m => GrayAddressCollision.address e s (code (some m))
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (M → Block n)
    |prob U (fun g => (transcript (g ∘ A (g 0)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤ ((Q+1).choose 2 : ℝ)/2^n := by
  sorry
