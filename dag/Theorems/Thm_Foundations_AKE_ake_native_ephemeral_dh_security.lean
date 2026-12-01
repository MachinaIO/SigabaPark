import Definitions.Def_Foundations_AKENativeEphemeralDH

open Foundations
open SigabaNeo Cslib ROM DLog DHSigncryptionROM AKEPartner
open DHROMChallengeInversion (Row)
open AKENativeEphemeralDH

theorem Foundations.AKE.ake_native_ephemeral_dh_security (k : ℕ) : ∃ K d : ℕ,∀ (five : Bool) (h : ROM.Params) (G : GroupDesc)
    (e : ℕ → ℕ → Fin k → ℕ) (bits : ℕ) (A : Machine (k+1)),
    (∀ B : Machine k, WinBits bits B.cost (prob (challenge G e B) (fun r => r.1=r.2))) →
    WinBits bits (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+1)^d))
      (prob (DHROMLiveHit.rows h G e A) (occurrence five G)) := by
  exact AKENativeEphemeralDH.primitive k
