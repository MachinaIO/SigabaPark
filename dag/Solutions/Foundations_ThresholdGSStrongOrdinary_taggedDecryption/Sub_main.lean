import Definitions.Def_Foundations_ThresholdGSStrongOrdinary

open Foundations Foundations.ThresholdGSStrongOrdinary
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open ROMStatefulDriver
open Cslib.Crypto.Protocols.SecretSharing
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem solution (c : ℕ) (handler : ℕ → ShamirRoot.Stage) (v e u p ad z st : ROM.Word) (d : PMF ROM.Word)
    (h : (encodeTuple [true::z,encodeTuple [v,e,u,p,ad],st]).length ≤ c)
    (next : ∀ k,(encodeTuple [encodeTuple [[true],v,z],st]).length ≤ k →
      (handler k).M.run (encodeTuple [encodeTuple [[true],v,z],st])=d) :
    (answer c handler).M.run (encodeTuple [true::z,encodeTuple [v,e,u,p,ad],st])=d := by
  exact Foundations.ThresholdGSStrongOrdinary.success c handler v e u p ad z st d h next
