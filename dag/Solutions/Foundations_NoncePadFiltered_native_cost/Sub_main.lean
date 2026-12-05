import Definitions.Def_Foundations_NoncePadFiltered

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob
open Foundations.NoncePadFiltered

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let L := f.outLen
    let T := (NoncePadPairJournal.machine m A).time
    let D := caller m L A
    let M := NoncePadDuplexWire.pre (NoncePadDuplexMachine.width D L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (NoncePadDuplexMachine.check D L).time M.time L*
        (ParallelReplyRelay.factor (NoncePadDuplexWire.post (NoncePadDuplexMachine.cap D L)) D.time L*
          (InlineFwd.fwdFactor0 (NoncePadJournalDriver.family m T (L+1)) (NoncePadJournalDriver.clock m T (L+1))
            (NoncePadJournalDriver.S T (L+1)) (encodeTuple [[]]).length*InlineFwd.wsFactor (encodeTuple [[]]).length*
              (4*(1+(NonceMAC.paramsWord m).length+A.cost+39)^7)))) := by
  exact Foundations.NoncePadFiltered.cost p f h eps H A
