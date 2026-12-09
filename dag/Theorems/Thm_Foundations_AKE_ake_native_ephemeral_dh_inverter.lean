import Definitions.Def_Foundations_AKENativeEphemeralDH

open Foundations
open SigabaNeo Cslib ROM DLog DHSigncryptionROM AKEPartner
open DHROMChallengeInversion (Row)
open AKENativeEphemeralDH

theorem Foundations.AKE.ake_native_ephemeral_dh_inverter {k : ℕ} (five : Bool) (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) :
    ∃ j≤A.time, prob (DHROMLiveHit.rows h G e A) (occurrence five G) ≤
      A.time*prob (challenge G e (DHROMLiveHit.inverter h A j 1)) (fun r => r.1=r.2) := by
  exact AKENativeEphemeralDH.selected five h G e A
