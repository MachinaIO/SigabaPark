import Definitions.Def_Foundations_ThresholdGSInternalSetup

open Foundations
open Foundations.ThresholdGSInternalSetup
open SigabaNeo Turing Cslib SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
open Foundations.ThresholdGSInternalSetup

theorem solution (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (g pk : (ZMod P)ˣ) (hg : g^q=1) :
    (machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk]) =
      (LinearSigma.draws q t p.threshold).map (fun r => initial p L num w b g pk (fun j => Shamir.share p r 0 j)) := by
  apply Foundations.ThresholdGSInternalSetup.run (w:=w) (b:=b) (t:=t) (hw:=hw) (hn:=hn) (hb:=hb) (g:=g) (pk:=pk) (hg:=hg) <;> assumption
