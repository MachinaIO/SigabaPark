import Definitions.Def_Foundations_BonehBoyenForgeryOutput

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ForgeryOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints
variable {K G H T : Type} [Field K] [AddCommGroup G] [Module K G]
variable [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]

theorem solution (pair : G → H → T) (B : G) (C : H) (V : T)
    (bil : ∀ x y : K, pair (x • B) (y • C)=(x*y) • V)
    (a m r w h : K) (cs : List K) (d : ℕ)
    (fresh : evalPoly m cs≠r) (verified : w*(a-m)+r=evalPoly a cs) :
    target pair m d (correct (evalPoly m cs-r) (w • B)
      (PolynomialOracle.quotient m cs (PolynomialOracle.powers a B 0 cs.length)))
      (tailPoint m B (descending a B d)) ((h*a^(d+2)) • C) (h • C) = (h*a^(d+1)) • V := by
  apply Foundations.BonehBoyen.ForgeryOutput.dcdh_output <;> assumption
