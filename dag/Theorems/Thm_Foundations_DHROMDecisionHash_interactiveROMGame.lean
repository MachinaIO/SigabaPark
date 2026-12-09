import Definitions.Def_Foundations_DHROMDecisionHash

open Foundations DHROMDecisionHash
open SigabaNeo SigabaNeo.Inline Cslib ROM ROMKDF CacheEncoding DLog DHSigncryptionROM
open SigncryptionAEPorts CSM MRoutine

/-- The complete interactive DH challenge with an independent genuine public ROM is implemented by a native adversary with live decision channels and an internal lazy hash cache, with zero probability loss. -/
theorem Foundations.DHROMDecisionHash.interactiveROMGame {k : ℕ} (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1)) :
    challenge G e (native h A)=experiment h G e A := by sorry
