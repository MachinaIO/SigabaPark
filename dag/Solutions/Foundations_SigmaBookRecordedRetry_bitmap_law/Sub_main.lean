import Definitions.Def_Foundations_SigmaBookRecordedRetry

namespace Foundations.SigmaBookRecordedRetry
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaBookReplay SigmaBookBitmap SigmaBookRecordTapes

theorem _root_.solution (A : Machine 1) (x b pre : List Bool) (i : Lengths) (B h : ℕ)
    (hb : b.length=i.coinsBefore) (hp : pre.length=i.challengesBefore)
    (allBits : i.challengesBefore+i.challengesAfter=B*h)
    (wire : ∀ (c v : List Bool),c.length=i.coinsAfter → v.length=i.challengesAfter →
       B≤(evaluate A x (b++c) (splitTape B h (pre++v))).1.length) :
    (recorder A x i B h).run (b++pre)=
      (uniformWord i.coinsAfter).bind fun c => (uniformWord i.challengesAfter).map fun v =>
        (evaluate A x (b++c) (splitTape B h (pre++v))).1.take B := by
  apply run <;> assumption

end Foundations.SigmaBookRecordedRetry
