import Definitions.Def_Foundations_FSForkEnd

open Foundations
open Cslib SigabaNeo ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open Yao.PrepWriter Cascade.PacketRoute FSForkController
open Foundations.FSForkEnd

theorem solution  {r : ℕ} (B : ℕ) (j k : Option (Fin r)) (c d x y a b : ROM.Word)
    (fit : (encodeTuple [held k d y,held j c x,a,b]).length≤B) :
    (FSForkEnd.machine B).run (encodeTuple [held k d y,held j c x,a,b])=PMF.pure (indexOut j k c d x y) := by
  apply FSForkEnd.law <;> assumption
