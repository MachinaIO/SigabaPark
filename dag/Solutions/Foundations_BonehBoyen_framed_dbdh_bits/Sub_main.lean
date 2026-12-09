import Definitions.Def_Foundations_BonehBoyenDBDHWrapper

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.DBDHWrapper
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (g : Group) (H s : ℕ) (hard : dbdh.HardAt g H)
    (budget : 2^s * loss g ≤ 2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (game g false)) (A.acceptProb (game g true)) := by
  apply Foundations.BonehBoyen.DBDHWrapper.bits <;> assumption
