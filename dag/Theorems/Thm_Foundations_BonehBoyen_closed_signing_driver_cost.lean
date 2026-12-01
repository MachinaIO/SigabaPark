import Definitions.Def_Foundations_BonehBoyenSigningDriver

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SigningDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot AdaptiveForgery JournalPort
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain

theorem Foundations.BonehBoyen.closed_signing_driver_cost : ∃ K d : ℕ, ∀ (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1),
    (machine p l Q N S A).cost≤K*(BLSClosedDriver.size ⟨1,by decide,stages p l Q N S A,A⟩+1)^d := by sorry
