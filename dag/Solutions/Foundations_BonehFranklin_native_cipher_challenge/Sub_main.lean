import Definitions.Def_Foundations_BonehFranklinKDFHybrid

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.KDFHybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ROM
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (g : Pairing.Params) (p : IBE.Params) (C : Components) (a : ℕ)
    (hash : Word → Word) (bit : Bool) (A : Machine 3) (header key : Word) :
    (ProbOracleComp.runWith (Cipher.ssOracle C.cipherParams C.cipher bit key)
      (BonehBoyen.CipherHybrid.client C.cipherParams (BonehBoyen.CipherHybrid.bfPlan g p a hash header)
        (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,g.g2 a])) {}) false).map Prod.fst =
      trial g p C a hash bit A header key := by
  apply Foundations.BonehFranklin.KDFHybrid.cipher <;> assumption
