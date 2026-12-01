import Definitions.Def_Foundations_OAEPGuardedReject

namespace Foundations.OAEPGuardedReject
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPMaskingROM OAEPGuardedGame
open scoped ENNReal


theorem _root_.solution {α : Type} (f : Format) (t v : Word) (st : ROM.State)
    (ht : t.length=f.h) (hv : v.length=f.z) (miss : st.table.lookup (true::v)=none)
    (next : Option Word × ROM.State → PMF α) :
    CloseTo ((unpad f.h f.z (t,v) st).bind fun a => next (OAEPData.read f.z f.digest a.1.2,a.2))
      ((unpad f.h f.z (t,v) st).bind fun a => next (none,a.2))
      ((st.table.length:ℝ≥0∞)*(1/2^f.h)+((2:ℝ≥0∞)^f.h)⁻¹) := by
  exact fresh_right f t v st ht hv miss next

end Foundations.OAEPGuardedReject
