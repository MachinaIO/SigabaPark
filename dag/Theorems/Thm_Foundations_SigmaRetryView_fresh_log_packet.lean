import Definitions.Def_Foundations_SigmaRetryView

namespace Foundations.SigmaRetryView
open SigabaNeo Cslib IDNamedFork IDHostCircuit ShamirRoot SigmaBookBitmap
open SigmaReplayTapeLayout (full)
open SigmaOrRawFields (domain)

theorem fresh_log_packet (A : Machine 1) (x b row : Wd) (g B h N : ℕ) (v : Fin B → C h) (bg : b.length=g)
    (fit : (encodeTuple [encodeTuple [b,full v],row]).length≤N) :
    let z := evaluate A x b v
    (keep A x g B h N).M.run (encodeTuple [encodeTuple [b,full v],row])=
      PMF.pure (encodeTuple [encodeTuple [encodeTuple [z.1,encodeTuple (z.2.take B)],b,full v],row]) := by
  apply Foundations.SigmaRetryView.packet <;> assumption

end Foundations.SigmaRetryView
