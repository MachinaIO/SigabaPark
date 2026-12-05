import Definitions.Def_Foundations_SigmaAdaptiveStop

namespace Foundations.SigmaAdaptiveStop
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaSessionInitTape

theorem earliest_transition {B h : ℕ} (A : Machine 1) (x bits : W) (v : Fin B → C h) (j : Fin B) (k : ℕ)
    (hit : stop A x bits v j=some k) :
    k≤bits.length ∧ marked A x bits v j k ∧ ∀ n<k,marked A x bits v j n=false := by
  sorry

end Foundations.SigmaAdaptiveStop
