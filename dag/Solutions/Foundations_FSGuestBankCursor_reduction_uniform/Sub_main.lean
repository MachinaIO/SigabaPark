import Definitions.Def_Foundations_FSGuestBankCursor

open Foundations
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP ElGamalM GGMHM
open Cascade.PacketRoute Yao.PrepWriter
open Foundations.FSGuestBankCursor

theorem solution  (n l : ℕ) (q : W) (tick fresh : Bool) (ss : List W) (cs : List (BitString l)) (d : BitString l) (log : List W) (i : ℕ)
    (fit : (encodeTuple (ws q tick fresh ss cs d log i)).length≤n) :
    (FSGuestBankCursor.machine n l).run (encodeTuple (ws q tick fresh ss cs d log i))=PMF.pure (encodeTuple
      [ss.headD [],List.ofFn (cs.headD d),encodeTuple (if tick then ss.tail else ss),
       FSGuestBankCursor.flat (if fresh then cs.tail else cs),encodeTuple (if fresh then log++[q] else log),
       List.replicate (if fresh then i+1 else i) true]) := by
  apply FSGuestBankCursor.law <;> assumption
