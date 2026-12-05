import Definitions.Def_Foundations_BonehBoyenForgeryCost

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ForgeryCost
open SigabaNeo Cslib Pairing PuncturedPoints

theorem solution (P : CP) (hq : 3<P.val.q) (d H s : ℕ) (divisors : List ℕ) (us : List (F P))
    (hard : qSDH.HardAt ⟨P.val,d,divisors⟩ H) (budget : 2^s*factor P d≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d us)) := by
  exact Foundations.BonehBoyen.ForgeryCost.bits P hq d H s divisors us hard budget A
