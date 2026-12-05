import Definitions.Def_Foundations_DHROMChallengeInversion

open Foundations DHROMChallengeInversion
open SigabaNeo Cslib ROM DLog DHSigncryptionROM ROMKDF ROMKDF.Recorder
open scoped ENNReal
open SigabaNeo.Inline GGMRoutine ROMKDF.CacheEncoding SigabaNeo.Tape Turing

/-- The concrete ROM log-extraction machine under the two DH challenges computes the same experiment on sampled exponents and the native hash transcript. -/
theorem solution (h : ROM.Params) (G : GroupDesc) (A : Machine 1) (j slot : ℕ) :
    let μ := (rows h A G).bind (attempt G A.time j slot)
    challenge G (fun _ b _ => b) (unary h A j slot)=μ ∧
    challenge G (fun a b o => if o=0 then a else b) (binary h A j slot)=μ := by
  exact DHROMChallengeInversion.games h G A j slot
