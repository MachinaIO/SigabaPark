import Definitions.Def_Foundations_OkamotoClockedExecution

namespace Foundations.OkamotoClockedExecution
open SigabaNeo Cslib DLog SigmaShares OkamotoClockedFork OkamotoClockedInverter
open SigmaMachineRewind

theorem _root_.solution (i : Config) [Fact i.P.q.Prime] (h : ZMod i.P.q) :
    (machine i).run (i.P.elt h.val)=(Okamoto.drawPair i.P.q i.t).bind fun ab =>
      let key := OkamotoSampledFork.packet i.P i.valid h ab
      let H := i.P.elt h.val
      (transcripts i (input i.P H key)).bind fun out =>
        (post i.P i.valid).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen i.P) out,key,H]) := by
  apply run <;> assumption

end Foundations.OkamotoClockedExecution
