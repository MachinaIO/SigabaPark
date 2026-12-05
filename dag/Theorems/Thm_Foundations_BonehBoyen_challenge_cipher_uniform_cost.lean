import Definitions.Def_Foundations_BonehBoyenChallengeCipher

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ChallengeCipher
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open ShamirRoot Cascade.PacketRoute Yao.PrepWriter

theorem Foundations.BonehBoyen.challenge_cipher_uniform_cost : ∃ K d : ℕ, ∀ (n : ℕ) (k c : W) (I E : Machine) (nested : Bool),
    (stage n k c I E nested).M.cost≤K*(size n k c I E+1)^d := by sorry
