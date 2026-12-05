import Definitions.Def_Foundations_SigmaAdaptiveStop

namespace Foundations.SigmaAdaptiveStop
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaSessionInitTape

theorem _root_.solution {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (k : ℕ)
    (hit : stop A x bits v j=some k) :
    k≤bits.length ∧ marked A x bits v j k ∧ ∀ n<k,marked A x bits v j n=false := by
  apply first <;> assumption

end Foundations.SigmaAdaptiveStop
