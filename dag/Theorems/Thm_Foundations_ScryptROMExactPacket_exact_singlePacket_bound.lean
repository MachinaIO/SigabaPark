import Definitions.Def_Foundations_ScryptROMExactPacket

namespace Foundations.ScryptROMExactPacket
open ScryptParallelROM

theorem exact_singlePacket_bound (n d : ℕ) (hd : 0<d) (room : d^2*(d+1)<2^n) (A : Batch n)
    (correct : ∀ h, A.eval h=scrypt h 0 d) : n*d^2 ≤ A.memory := by sorry

end Foundations.ScryptROMExactPacket
