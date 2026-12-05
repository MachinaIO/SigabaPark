import Definitions.Def_Foundations_FSSignatureForkTape

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSSerializedFork FSBankFork
open Foundations.FSSignatureForkTape

theorem Foundations.FSSignatureForkTape.reduction_uniform {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (cap : ℕ) (A : Machine 2) (guest : Machine) (n : ℕ)
    (hw : (paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) (ht : A.time≤n)
    (S B : Machine) (hs : S=seed (4*n+2) A.time)
    (hb : B=FSSigningBank.bankM (FSSimPacket.sampler (I.machine Alg.simulate) n p.chalLen) n A.time)
    (ok : ∀ coins ∈ (uniformWord A.time).support,∀ s ∈
       (B.run
        (encodeTuple [encodeTuple [paramsWord R p,R.encY y],coins])).support,
       FSPhysicalFork.Ready guest (fun raw => algorithm ps p I y cap A coins (FSSigningBank.decode p A.time raw)) s) :
    (S.andThenLin (pipeline B guest (A.time+1) p.chalLen)).run (encodeTuple [encodeTuple [paramsWord R p,R.encY y]])=
      (FSNativeBranches.forks ps p I y cap A (bank p A (FSForgeExtraction.simSource p I y))).map (FSSerializedFork.report p) := by sorry
