import Definitions.Def_Foundations_BonehFranklinEagerCipher

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.EagerCipher
open SigabaNeo Cslib ROM IndexedSimulator

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (input : Word) :
    (A.runWith (challenger P.val p C b u a) input ({},ROM.empty)).map visible =
      (Probability.PMF.pi (fun _ : Id p => BLSGroupROM.uniformScalar P)).bind (trial P p C b u a A input) :=
  Foundations.BonehFranklin.EagerCipher.adaptive P p C b u a A input
