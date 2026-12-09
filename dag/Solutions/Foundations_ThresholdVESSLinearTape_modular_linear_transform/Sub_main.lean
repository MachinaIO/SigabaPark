import Definitions.Def_Foundations_ThresholdVESSLinearTape

open Foundations
open Foundations.ThresholdVESSLinearTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull
open ThresholdVESSBoardTape (flat field)
open ThresholdElGamalInterpolationTape (powers product_ofFn)
variable {q P n m : ℕ} [Fact q.Prime] [NeZero P]
open Foundations.ThresholdVESSLinearTape

theorem solution (w b : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : q≤2^b) (A : Fin m → Fin n → ZMod q) (v : Fin n → (ZMod P)ˣ) :
    (machine P w b A).run (encodeTuple [ThresholdVESSSimBatch.bases w v])=
      PMF.pure (encodeTuple (List.ofFn fun i => ThresholdRSAUnitTape.word w (evaluate (A i) v))) := by
  apply Foundations.ThresholdVESSLinearTape.run (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (A:=A) (v:=v) <;> assumption
