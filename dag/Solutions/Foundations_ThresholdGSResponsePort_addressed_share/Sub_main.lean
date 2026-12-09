import Definitions.Def_Foundations_ThresholdGSResponsePort

open Foundations
open Foundations.ThresholdGSResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L) (i : Fin N)
open Foundations.ThresholdGSResponsePort

theorem solution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (v u : (ZMod P)ˣ) (hv : v^q=1) (ys : L → ZMod q) :
    (port p L num i w b).M.run (input L num w b v u ys)=
      PMF.pure (ThresholdRSAUnitTape.word w (publicShares p L v u ys i)) := by
  apply Foundations.ThresholdGSResponsePort.run (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (v:=v) (u:=u) (hv:=hv) (ys:=ys) <;> assumption
