import Definitions.Def_Foundations_BonehBoyenSearchWrapper

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SearchWrapper
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing
open RSAHashStages RSAHashWires ShamirRoot

theorem Foundations.BonehBoyen.framed_qsdh_bits (g : Group) (d H s : ℕ) (divisors : List ℕ) (hard : qSDH.HardAt ⟨g,d,divisors⟩ H)
    (budget : 2^s * factor (lengths g d true) ≤ 2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (qGame g d)) := by sorry
