import Definitions.Def_Foundations_ThresholdVESSSimBatch

open Foundations
open Foundations.ThresholdVESSSimBatch
open SigabaNeo Cslib SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull ThresholdGSFlatVector PrimeShamirTapeSchemes PrimeShamirWords
open ThresholdVESSBoardTape (flat field)
variable {q n m k P : ℕ} [Fact q.Prime] [NeZero P]
open Foundations.ThresholdVESSSimBatch

theorem solution (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (fs : Fin m → Form q k)
    (pos neg : Fin n → Fin m) (u v : Fin n → (ZMod P)ˣ) (c : ZMod q) :
    (tape P w b t fs pos neg).run (encodeTuple [toBits b c.val,bases w u,bases w v])=
      (LinearSigma.draws q t k).map (fun r => record w b pos neg u v (fun j => PrimeShamirWords.eval (fs j) c r)) := by
  apply Foundations.ThresholdVESSSimBatch.run (w:=w) (b:=b) (t:=t) (hw:=hw) (hn:=hn) (hb:=hb) (fs:=fs) (pos:=pos) (neg:=neg) (u:=u) (v:=v) (c:=c) <;> assumption
