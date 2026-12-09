import Definitions.Def_Foundations_SigmaBookHistoryCredit

namespace Foundations.SigmaBookHistoryCredit
open SigabaNeo Cslib SigmaBookSnapshot SigmaBookRetryMass FSSavedRun SigmaReplayCutoff
open scoped ENNReal

theorem _root_.solution (A : Machine 1) (h : ℕ) (x : W) (B K : ℕ) (bound : K≤2^h)
    (ok : Fin B → W × Log → Bool) :
    mean (walk (verifier h) (A.machine.runOracle A.time x >>= finish) [])
      (fun hist => ∑ j : Fin B,cost h K (ok j) (observe j.val hist)) ≤ 2*B := by
  apply aggregate <;> assumption

end Foundations.SigmaBookHistoryCredit
