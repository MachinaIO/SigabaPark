import Definitions.Def_Foundations_HybridROMNative

namespace Foundations.HybridROMNative
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib Turing ROM
open ROMKDF ROMKDF.Recorder CacheEncoding GGMRoutine
open MerkleBounds


theorem _root_.solution : ∃ K d : ℕ,∀ h (A : Machine 1),
    (machine h A).cost≤K*(h.maxInput+h.outLen+A.cost+1)^d := by
  exact uniform

end Foundations.HybridROMNative
