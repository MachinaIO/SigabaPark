import Definitions.Def_Foundations_ReceiverDHReduction

open Foundations SigabaNeo DLog DHSigncryptionROM ReceiverDHReduction

/-- The interactive DH assumption for the static ROM signcryption reduction implies the receiver-only assumption at a loss of three bits. The machine preserves the clock and its description-inclusive cost grows by at most five. -/
theorem Foundations.ReceiverDHReduction.bits (G : GroupDesc) (bits : ℕ) (h : I2CDH G (bits+3)) : ICDH G bits := by sorry
