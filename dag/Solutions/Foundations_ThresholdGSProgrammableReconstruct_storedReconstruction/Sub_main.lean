import Definitions.Def_Foundations_ThresholdGSProgrammableReconstruct

open Foundations Foundations.ThresholdGSProgrammableReconstruct
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open Cslib.Crypto.Protocols.SecretSharing ThresholdGSInternalSetup
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem solution (w b B : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1)
    (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v : H) (u : Option H) (st : ROM.Word)
    (hi : (encodeTuple [ThresholdGSOracleTape.reply H w v u,layout (initial p L num w b g pk ys) st]).length≤B) :
    let store := layout (initial p L num w b g pk ys) st
    (ThresholdGSProgrammableReconstruct.machine (P:=P) p L num w b B).M.run (encodeTuple [ThresholdGSOracleTape.reply H w v u,store]) =
      PMF.pure (encodeTuple [ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => ThresholdElGamalFull.publicShares p L v z ys i),store]) := by
  exact Foundations.ThresholdGSProgrammableReconstruct.run H p L num w b B hw hn hb order g pk ys v u st hi
