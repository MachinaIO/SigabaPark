import Definitions.Def_Foundations_FSGuestSigningTape

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog Turing.MultiTapeTM GlueP ElGamalM
open FSSignatureReplay FSClockedReplay FSReplayPass Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open GeneralLamport.Native.QueryLength
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open Foundations.FSGuestSigningTape

theorem Foundations.FSGuestSigningTape.reduction_uniform  (ps : Signature.Params) (p : SigmaProtocol.Params) (m : ROM.Word) (s : Cache p) (n : ℕ)
    (sample : Sample p) (fit : ∀ w ∈ [m,sample.1,List.ofFn sample.2.1,sample.2.2,FSGuestSigningTape.table s,encodeTuple s.log],w.length≤n) :
    let r := (signer ps p).step sample m
    (FSGuestSigningTape.stage ps n).M.run (encodeTuple [m,sample.1,List.ofFn sample.2.1,sample.2.2,FSGuestSigningTape.table s,encodeTuple s.log])=
      PMF.pure (encodeTuple [r.1,FSGuestSigningTape.table (s.record r.2),encodeTuple (s.record r.2).log]) := by sorry
