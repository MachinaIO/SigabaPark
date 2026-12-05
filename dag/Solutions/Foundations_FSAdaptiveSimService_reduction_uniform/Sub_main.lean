import Definitions.Def_Foundations_FSAdaptiveSimService

open Foundations
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ROM SigmaProtocol FSAdaptiveHybrid FiatShamirROMProgramming
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot GlueP ElGamalM
open Foundations.FSAdaptiveSimService

theorem solution  (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (early : Bool) (C M : Machine) (n : ℕ) (w : ROM.Word) (s : ROM.State)
    (valid : C.run w=PMF.pure [(request R w).isSome]) (hw : w.length≤n)
    (ht : (FSCacheTape.wire s.table).length≤n) (hm : M.time≤n)
    (onValid : ∀ x y,request R w=some (x,y) →
      M.run (encodeTuple [w,FSCacheTape.wire s.table])=
        (if early then simulated p I y s (R.encY y) else programmed p I x y s (R.encY y)).map FSAdaptiveSimService.output) :
    (FSAdaptiveSimService.machine C M n).run (encodeTuple [w,FSCacheTape.wire s.table])=
      (kernel R p I h early (0,w) s).map FSAdaptiveSimService.output := by
  apply FSAdaptiveSimService.law <;> assumption
