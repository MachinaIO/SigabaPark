import Definitions.Def_Foundations_DHROMLiveHitBits

open Foundations DHROMLiveHitBits
open SigabaNeo Cslib ROM DLog ROMKDF DHSigncryptionROM MerkleBounds
open DHROMLiveHit
open DHROMAdaptiveIdentityHit (found)
open Foundations.DHROMLiveHitBits

/-- Interactive DH bounds adaptive ROM secret hits with explicit query loss and a uniform polynomial time and description bound for the whole compiled inverter. -/
theorem Foundations.DHROMLiveHitBits.interactiveSecurity (k : ℕ) : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (bits slot : ℕ) (A : Machine (k+1)),
    (∀ B : Machine k, WinBits bits B.cost (prob (challenge G e B) (fun r => r.1=r.2))) →
    WinBits bits (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d))
      (prob (rows h G e A) (found G slot)) := by sorry
