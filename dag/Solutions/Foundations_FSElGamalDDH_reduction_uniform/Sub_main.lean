import Definitions.Def_Foundations_FSElGamalDDH

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.DLog Foundations.FSElGamalDDH
open scoped ENNReal

theorem solution {S : Type} (P : ZpParams) (messages : Word → PMF (S × Schnorr.Stmt P × Schnorr.Stmt P)) (next : S → Word → Word → ZMod P.p → PMF Bool) (hv : P.Valid) :
    Crypto.Game.advantage (real P messages next false) (real P messages next true) ≤
      Crypto.Game.advantage (P.desc.ddhReal.bind (test P messages next false))
        (P.desc.ddhIdeal.bind (test P messages next false)) +
      Crypto.Game.advantage (P.desc.ddhIdeal.bind (test P messages next true))
        (P.desc.ddhReal.bind (test P messages next true)) := by
  exact FSElGamalDDH.bound P messages next hv
