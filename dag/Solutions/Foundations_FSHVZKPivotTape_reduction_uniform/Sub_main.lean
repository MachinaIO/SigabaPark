import Definitions.Def_Foundations_FSHVZKPivotTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib ROM GlueP ElGamalM
open Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter FSCacheTape FSHVZKPackets
open Foundations.FSHVZKPivotTape

theorem solution  (n : ℕ) (w a : ROM.Word) (s : ROM.State) (hw : w.length≤n) (ha : a.length≤n) (ht : (wire s.table).length≤n) :
    (FSHVZKPivotTape.tail n).run (frame a++FSHVZKResume.save (FSHVZKPivotTape.job w s))=
      PMF.pure (encodeTuple [(FSHVZKForward.finish w s a).1,wire (FSHVZKForward.finish w s a).2.table]) := by
  apply FSHVZKPivotTape.resume <;> assumption
