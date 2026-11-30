import Definitions.Def_Foundations_SafePrimeGames

open Cslib Foundations Foundations.SafePrimeDigest Foundations.Schnorr Foundations.DLog

theorem Foundations.SafePrimeDigest.dlog_success (P : ZpParams) (hv : P.Valid) (odd : P.q%2=1) (A : Finder P) (γ : Fin P.q) :
    wins P A γ ≤ attack P hv A (gen P^γ.val) (γ.val : ZMod P.q) := by sorry
