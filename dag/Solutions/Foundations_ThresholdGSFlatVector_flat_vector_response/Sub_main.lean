import Definitions.Def_Foundations_ThresholdGSFlatVector

open Foundations
open Foundations.ThresholdGSFlatVector
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot ThresholdGSResponsePort
open PrimeShamirTapeSchemes PrimeShamirTape PrimeShamirWords
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
open Foundations.ThresholdGSFlatVector

theorem solution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (v u : (ZMod P)ˣ) (hv : v^q=1)
    (ys : L → ZMod q) : (machine p L num w b).run (input L num w b v u ys)=PMF.pure
      (encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L v u ys i))) := by
  apply Foundations.ThresholdGSFlatVector.law (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (v:=v) (u:=u) (hv:=hv) (ys:=ys) <;> assumption
