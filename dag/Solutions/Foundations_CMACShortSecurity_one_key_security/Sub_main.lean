import Definitions.Def_Foundations_CMACShortSecurity

open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
open CMACOneBlockSecurity (tag test trace)
open Foundations.CMACShortSecurity

theorem solution (n T Q : ℕ) (ht : T<n) (r : List Bool) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Relay.WordLe T) (Block n)) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let e := paddedWord n T ht
    let d := twice r hr
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    let t := test d (forward e a)
    let win := fun {X : Type} (H : PMF (X → Block n)) (b : Tree X (Block n)) => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+1) ∧
      |win (F.map fun g => tag d g ∘ e) a - win V a| ≤ |win F t-win U t|+(Q:ℝ)/2^n := by
  exact Foundations.CMACShortSecurity.security n T Q ht r hr F a limit
