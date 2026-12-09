import Definitions.Def_Foundations_OAEPMaskRisk

namespace Foundations.OAEPMaskRisk
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPMaskingROM
open scoped ENNReal


theorem _root_.solution {α : Type} (h z : ℕ) (d : Word) (st : ROM.State) (hd : d.length=z)
    (next : Pair × ROM.State → PMF α) :
    CloseTo ((uniformWord h).bind fun r => (pad h z r d st).bind next)
      ((uniformWord h).bind fun r =>
        (write (params h z) false z r st).bind (tail true h z r d next))
      ((st.table.length:ℝ≥0∞)*(1/2^h)+(st.table.length:ℝ≥0∞)*(1/2^z)) := by
  exact adaptive h z d st hd next

end Foundations.OAEPMaskRisk
