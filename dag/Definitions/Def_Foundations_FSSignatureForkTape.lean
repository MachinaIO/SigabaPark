import Definitions.Def_Foundations_FSInitializedFork
import Definitions.Def_Foundations_FSSerializedFork

/-! # Exact ROM signature fork with a native signing bank and controller
The assembled tape returns the named index and both transcripts of the stable
fork game for every supplied guest satisfying the fixed-coin single-pass law. -/
namespace Foundations.FSSignatureForkTape
open Cslib SigabaNeo ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSSerializedFork FSBankFork
variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)
theorem law (cap : ℕ) (A : Machine 2) (guest : Machine) (n : ℕ)
    (hw : (paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) (ht : A.time≤n)
    (S B : Machine) (hs : S=seed (4*n+2) A.time)
    (hb : B=FSSigningBank.bankM (FSSimPacket.sampler (I.machine Alg.simulate) n p.chalLen) n A.time)
    (ok : ∀ coins ∈ (uniformWord A.time).support,∀ s ∈
       (B.run
        (encodeTuple [encodeTuple [paramsWord R p,R.encY y],coins])).support,
       FSPhysicalFork.Ready guest (fun raw => algorithm ps p I y cap A coins (FSSigningBank.decode p A.time raw)) s) :
    (S.andThenLin (pipeline B guest (A.time+1) p.chalLen)).run (encodeTuple [encodeTuple [paramsWord R p,R.encY y]])=
      (FSNativeBranches.forks ps p I y cap A (bank p A (FSForgeExtraction.simSource p I y))).map (report p) := by
  exact (FSInitializedFork.law p I y A guest n hw hy hl ht S B hs hb (algorithm ps p I y cap A) ok).trans
    (FSSerializedFork.law ps p I y cap A (FSForgeExtraction.simSource p I y))
end Foundations.FSSignatureForkTape
