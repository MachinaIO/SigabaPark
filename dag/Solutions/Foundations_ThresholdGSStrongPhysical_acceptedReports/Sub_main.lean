import Definitions.Def_Foundations_ThresholdGSStrongPhysical

open Foundations Foundations.ThresholdGSStrongPhysical
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open ThresholdGSReportExecution ThresholdGSReportLoop

theorem solution (M : Machine) (w B K cap : ℕ) (keys corrupt pk st base vec aux : ROM.Word) (ok : Bool)
    (d : PMF ROM.Word)
    (h : (encodeTuple [encodeTuple [vec,encodeTuple [encodeTuple [keys,corrupt,pk],st]],encodeTuple [encBit ok,base,aux]]).length ≤ cap)
    (success : ok=true → ∀ c,(input st base keys vec [] (encodeTuple [keys,corrupt,pk])).length ≤ c →
      (rows M w B K c).M.run (input st base keys vec [] (encodeTuple [keys,corrupt,pk]))=d) :
    (restore M w B K cap).M.run (encodeTuple [encodeTuple [vec,encodeTuple [encodeTuple [keys,corrupt,pk],st]],encodeTuple [encBit ok,base,aux]]) =
      if ok then d else PMF.pure (encodeTuple [[],encodeTuple [encodeTuple [keys,corrupt,pk],st]]) := by
  exact Foundations.ThresholdGSStrongPhysical.restored M w B K cap keys corrupt pk st base vec aux ok d h success
