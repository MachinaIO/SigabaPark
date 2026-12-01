import Definitions.Def_Foundations_ThresholdGSStrongOrdinary

open Foundations Foundations.ThresholdGSStrongOrdinary
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open ROMStatefulDriver
open Cslib.Crypto.Protocols.SecretSharing
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem solution (F : Plan 6 3) (A : Machine 4) (nin out : ℕ) :
    let D := client F A nin
    (reducer F A nin out).cost ≤ (InlineFwd.fwdFactor0 (ports F D.time out []) (ROMStatefulDriver.clock F D.time out [])
      (width F D.time out []) 0 * InlineFwd.wsFactor 0)*D.cost := by
  exact Foundations.ThresholdGSStrongOrdinary.clock F A nin out
