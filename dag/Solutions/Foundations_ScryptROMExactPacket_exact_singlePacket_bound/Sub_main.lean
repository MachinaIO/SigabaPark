import Definitions.Def_Foundations_ScryptROMExactPacket

open Foundations Foundations.ScryptROMExactPacket
open ScryptParallelROM

theorem solution (n d : ℕ) (hd : 0<d) (room : d^2*(d+1)<2^n) (A : Batch n)
    (correct : ∀ h, A.eval h=scrypt h 0 d) : n*d^2 ≤ A.memory := by
  exact Foundations.ScryptROMExactPacket.exact_memory n d hd room A correct
