import Definitions.Def_Foundations_FSAdaptiveConversationPort

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol Turing MultiTapeTM SigabaNeo.Tape.Prog
open GlueP ElGamalM Yao.PrepWriter Cascade.PacketRoute FiatShamirROMProgramming FiatShamirROMComputational
open FSHVZKPackets
open Foundations.FSAdaptiveConversationPort

theorem solution  (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (C : Machine) (Y n : ℕ) (w : ROM.Word) (s : ROM.State)
    (fixed : ∀ y : R.Y,(R.encY y).length=Y) (valid : C.run w=PMF.pure [(request R w).isSome])
    (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n) :
    let T := FSAdaptiveConversationPort.sample R p I Y n
    let N := n+T.time
    (FSAdaptiveSimService.machine C (procedure T N) (N+(procedure T N).time)).run (encodeTuple [w,FSCacheTape.wire s.table])=
      (FSAdaptiveHybrid.kernel R p I h true (0,w) s).map FSAdaptiveSimService.output := by
  apply FSAdaptiveConversationPort.simulated_port <;> assumption
