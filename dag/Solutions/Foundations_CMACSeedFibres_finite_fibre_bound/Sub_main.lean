import Definitions.Def_Foundations_CMACSeedFibres

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF HashComposeTrace PrefixCBCExpansion
open CMACSeedPoint (patched count)
open CMACOneBlockSecurity (tag test trace zero_iff)
open Foundations.CMACSeedFibres

theorem solution (n Q : ℕ) (d : Block n → Block n) (D : ℕ)
    (bound : ∀ x,(Finset.univ.filter (fun s => d s=x)).card≤D) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧
      |win (F.map (tag d)) a - win U a| ≤
        |win F (test d a) - win U (test d a)| + ((Q*D:ℕ):ℝ)/2^n := by
  exact Foundations.CMACSeedFibres.security n Q d D bound F a limit
