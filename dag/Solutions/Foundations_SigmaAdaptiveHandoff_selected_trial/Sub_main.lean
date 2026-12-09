import Definitions.Def_Foundations_SigmaAdaptiveHandoff

namespace Foundations.SigmaAdaptiveHandoff
open SigabaNeo Cslib IDNamedFork SigmaAdaptiveStop SigmaAdaptiveQueue SigmaSessionInitTape SigmaReplayTapeLayout

theorem _root_.solution {B h : ℕ} (i : Config) (A : Machine 1) (x coins : W) (v : Fin B → C h) (j : Fin B)
    (flag : Bool) (r : W) (k : ℕ) (cg : coins.length=i.g) (nw : B*h=i.n) (rw : r.length=i.record)
    (hit : stop A x coins v j=some k) :
    (sample i).run (rowOf i A x coins v j flag r).2=
      (uniformWord i.g).bind fun c => (uniformWord i.n).map fun d =>
        encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n (coins.take k) (prior v j) c d,r] := by
  apply selected_run <;> assumption

end Foundations.SigmaAdaptiveHandoff
