import Definitions.Def_Foundations_OAEPDigestBound

namespace Foundations.OAEPDigestBound
open SigabaNeo Cslib ROM OAEPMaskingROM
open scoped ENNReal


theorem _root_.solution (f : OAEPGuardedGame.Format) (seed v : Word) (s : ROM.State)
    (hs : seed.length=f.h) (hv : v.length=f.z)
    (miss : s.table.lookup (code false seed)=none) :
    (call (params f.h f.z) false f.z seed s).toOuterMeasure
      {a | (OAEPData.read f.z f.digest (OTP.xorWord v a.1)).isSome} ≤ ((2:ℝ≥0∞)^f.h)⁻¹ := by
  exact fresh_call f seed v s hs hv miss

end Foundations.OAEPDigestBound
