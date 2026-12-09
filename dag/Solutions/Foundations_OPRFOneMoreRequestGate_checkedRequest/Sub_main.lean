import Definitions.Def_Foundations_OPRFOneMoreRequestGate

open Foundations Foundations.OPRFOneMoreRequestGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter BLSRecognition
open OPRFOneMoreTapeView
variable {G Y : Type}

theorem solution (C : Codec G Y) (R : Message C.group) (B : ℕ) (M : Machine) (w s : ROM.Word)
    (hi : (encodeTuple [w,s]).length≤B) :
    (stage C R B M).M.run (encodeTuple [w,s])=effect C M w s := by
  exact Foundations.OPRFOneMoreRequestGate.law C R B M w s hi
