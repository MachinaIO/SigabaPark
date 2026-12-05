import Definitions.Def_Foundations_BonehFranklinCipherClient

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.CipherClient
open SigabaNeo Cslib IndexedSimulator EagerCipher
open ROM (Word)
open BonehBoyen.CipherHybrid

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (H : ℕ)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m)
    (E : Word × IBE.GameState → Prop) (legal : ∀ z, E z → ∃ i, z.2.targets[if b then 1 else 0]?=some i) :
    prob (TicketExperiment.keyGame P p C b A H C.cipherParams.keyLen true)
        (fun z => z.2.stopped=false ∧ E (z.1,z.2.native)) =
      prob (world P p C b A) E / (A.time+1 : ℕ) :=
  Foundations.BonehFranklin.CipherClient.endpoint P p C b A H messages E legal
