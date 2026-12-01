import Definitions.Def_Foundations_FSSerializedFork

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay Probability OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open Foundations.FSSerializedFork

theorem Foundations.FSSerializedFork.reduction_uniform {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :
    (uniformWord A.time).bind (fun coins => (bank p A D).bind (fun samples =>
      (Forking.fork (PMF.pure samples) (algorithm ps p I y cap A coins)).map FSPhysicalFork.extracted))=
    (FSNativeBranches.forks ps p I y cap A (bank p A D)).map (FSSerializedFork.report p) := by sorry
