import Definitions.Def_Foundations_SAEPChallengeCoupling

namespace Foundations.SAEPChallengeCoupling
open Cslib Cslib.Probability Cslib.Interactive SigabaNeo ROM OAEPPlusROM
open scoped ENNReal


theorem _root_.solution {α : Type} (w : Widths) (m : Word) (st : ROM.State) (hm : m.length=w.msg)
    (next : Word × ROM.State → PMF α) :
    CloseTo ((uniformWord w.seed).bind fun r => (saepPad w m r st).bind next)
      ((uniformWord w.seed).bind fun r => (fresh w m r st).bind next)
      ((st.table.length : ℝ≥0∞)*(1/2^w.seed)) := by
  exact adaptive w m st hm next

end Foundations.SAEPChallengeCoupling
