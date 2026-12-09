import Definitions.Def_Foundations_BonehFranklinCipherClient

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CipherClient
open SigabaNeo Cslib IndexedSimulator EagerCipher
open ROM (Word)
open BonehBoyen.CipherHybrid

theorem Foundations.BonehFranklin.cipher_oracle_endpoint (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (u : Pairing.TwistPoint)
    (a : ℕ) (A : Machine 3) (input key : Word) (tab : Table P p)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    EagerCipher.trial P p (UniformEndpoint.fixed C key) b u a A input tab =
      (ProbOracleComp.runWith (Cipher.ssOracle C.cipherParams C.cipher b key) (program P p C a tab A input) false).map
        (fun r => (r.1.1,r.1.2.1)) := by sorry
