import Definitions.Def_Foundations_SafePrimeDigest

open Cslib Foundations Foundations.SafePrimeDigest Foundations.Schnorr Foundations.DLog

theorem Foundations.SafePrimeDigest.collision_extract  {P : ZpParams} (hv : P.Valid) (odd : P.q % 2 = 1) (γ : ℕ)
    (a b : Msg P.q) (hne : a ≠ b)
    (hit : digest (root P (gen P)) (root P (gen P ^ γ)) a =
           digest (root P (gen P)) (root P (gen P ^ γ)) b) :
    letI := fact_q hv
    solve a b = (γ : ZMod P.q) := by sorry
