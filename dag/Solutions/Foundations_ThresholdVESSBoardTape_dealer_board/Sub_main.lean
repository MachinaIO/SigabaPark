import Definitions.Def_Foundations_ThresholdVESSBoardTape

open Foundations
open Foundations.ThresholdVESSBoardTape
open SigabaNeo Cslib SigabaNeo.Lattices.Algo ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes ThresholdGSFlatVector
variable {q k N P : ℕ} [Fact q.Prime] [NeZero P]
open Foundations.ThresholdVESSBoardTape

theorem solution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g : (ZMod P)ˣ) (pk : Fin N → (ZMod P)ˣ)
    (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin (N*b) → ZMod q) :
    (tape x k P w b).run (encodeTuple [ThresholdRSAUnitTape.word w g,pack b a,
      flat (fun i => ThresholdRSAUnitTape.word w (pk i)),pack b r]) =
      PMF.pure (encodeTuple ((roster k N b).map fun j => ThresholdRSAUnitTape.word w (output g pk x a r j))) := by
  apply Foundations.ThresholdVESSBoardTape.run (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (g:=g) (pk:=pk) (x:=x) (a:=a) (r:=r) <;> assumption
