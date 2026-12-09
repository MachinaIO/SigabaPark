import Definitions.Def_Foundations_ThresholdGSPhysicalShares

open Foundations Foundations.ThresholdGSPhysicalShares
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull
open ThresholdGSReportExecution ThresholdGSReportLoop ThresholdGSStrongPhysical
open Cascade.PacketChain Cascade.PacketRoute PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem solution (M : Machine) (w b B c : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ z : H,z^q=1) (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v : H) (u : Option H) (st : Word)
    (fit : ∀ z,u=some z → Fits M w B (ThresholdRSAUnitTape.word w v.val)
      (ThresholdGSInternalSetup.initial p L num w b g pk ys) (jobs H p L w g pk ys v z) st [])
    (hi : (encodeTuple [ThresholdGSOracleTape.reply H w v u,
      ThresholdGSProgrammableReconstruct.layout (ThresholdGSInternalSetup.initial p L num w b g pk ys) st]).length ≤ c) :
    let view := ThresholdGSInternalSetup.initial p L num w b g pk ys
    (decryption M w B N c (ThresholdGSProgrammableReconstruct.machine (P:=P) p L num w b)).M.run
      (encodeTuple [ThresholdGSOracleTape.reply H w v u,ThresholdGSProgrammableReconstruct.layout view st]) =
      match u with
      | none => PMF.pure (encodeTuple [[],encodeTuple [view,st]])
      | some z => fold M (ThresholdRSAUnitTape.word w v.val) view (jobs H p L w g pk ys v z) st [] := by
  exact Foundations.ThresholdGSPhysicalShares.decryptionLaw H p L num M w b B c hw hn hb order g pk ys v u st fit hi
