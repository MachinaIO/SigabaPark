import Definitions.Def_Foundations_IDHostTranscript

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostTranscript Foundations.IDHostExtract Foundations.IDHostSchedule Foundations.IDHostCircuit
open Foundations.IDNamedFork (evaluate)

/-- Canonical physical extraction packets on matching nominations for the spliced replay. -/
theorem solution (k : Config) (s : Sample k.pass) (p y : W) (j : Fin k.pass.r) (z z' : W)
    (left : IDRepeatedHost.readSlot (evaluate k.pass.A s.x s.bits s.left).1=some (j,z))
    (right : IDRepeatedHost.readSlot (evaluate k.pass.A s.x s.bits (mix s)).1=some (j,z')) :
    IDHostPost.args k.pass.r (saved k s p y)=
      encodeTuple [p,y,(evaluate k.pass.A s.x s.bits s.left).2.getD j [],List.ofFn (s.left j),z,List.ofFn (s.right j),z'] := by
  exact selected k s p y j z z' left right
