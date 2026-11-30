import Definitions.Def_Foundations_CMACOneBlockSecurity

open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
open CMACSeedPoint (patched)
open Foundations.CMACOneBlockSecurity

theorem solution (n Q : ℕ) (r : List Bool) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let d := CMACMaskPermutation.mask r
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧
      |win (F.map (tag d)) a - win U a| ≤
        |win F (test d a) - win U (test d a)| + (Q:ℝ)/2^n := by
  exact Foundations.CMACOneBlockSecurity.security n Q r hr F a limit
