import Definitions.Def_Foundations_FSOnlineTerminalTape

open Foundations
open SigabaNeo Cslib Turing MultiTapeTM ROM SigmaProtocol FiatShamirROMSound FSSoundDispatch FSFinalPort
open SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter
open Foundations.FSOnlineTerminalTape

theorem solution (h : ROM.Params) (A : Machine 1) (v : ROM.Word → PMF ROM.Word) (N B : ℕ) (sel : Bool) (w : ROM.Word) (s : St) (fit : w.length≤B)
    (good : FSLocalHash.Good h N s.1) (width : FSOnlineExecution.Width h v)
    (cache : ∀ q c,s.1.table.lookup q=some c → c.length≤h.outLen) :
    FSOnlineTerminalTape.terminal h A v N B sel w s=FSOnlineSound.terminal h A v sel w s := by
  apply FSOnlineTerminalTape.law <;> assumption
