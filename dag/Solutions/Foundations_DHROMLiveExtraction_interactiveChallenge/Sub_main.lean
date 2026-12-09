import Definitions.Def_Foundations_DHROMLiveExtraction

open Foundations DHROMLiveExtraction
open SigabaNeo Cslib ROM ROMKDF CacheEncoding DLog DHSigncryptionROM
open Foundations.DHROMLiveExtraction

/-- The compiled interactive-DH inverter runs the supplied adaptive client and postprocesses its actual ROM log in the runtime DH challenge game. -/
theorem solution {k : ℕ} (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (P : Machine) (A : Machine (k+1)) :
    challenge G e (machine h P A)=experiment h G e P A := by
  exact DHROMLiveExtraction.game h G e P A
