import Definitions.Def_Foundations_FSInitializedFork

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Probability
open FSSignatureReplay FSBankFork
open Foundations.FSInitializedFork

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (A : Machine 2)
    (guest : Machine) (n : ℕ) (hw : (paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) (ht : A.time≤n)
    (S B : Machine) (hs : S=seed (4*n+2) A.time)
    (hb : B=FSSigningBank.bankM (FSSimPacket.sampler (I.machine Alg.simulate) n p.chalLen) n A.time)
    (alg : Word → List (Sample p) → FSPhysicalFork.V (A.time+1) p.chalLen → FSPhysicalFork.Row (A.time+1))
    (ok : ∀ coins ∈ (uniformWord A.time).support,∀ s ∈
       (B.run
        (encodeTuple [encodeTuple [paramsWord R p,R.encY y],coins])).support,
       FSPhysicalFork.Ready guest (fun bank => alg coins (FSSigningBank.decode p A.time bank)) s) :
    (S.andThenLin (pipeline B guest (A.time+1) p.chalLen)).run (encodeTuple [encodeTuple [paramsWord R p,R.encY y]])=
      (uniformWord A.time).bind (fun coins => (FSClockedReplay.bank p A (FSForgeExtraction.simSource p I y)).bind
        (fun bank => (Forking.fork (PMF.pure bank) (alg coins)).map FSPhysicalFork.extracted)) := by
  apply FSInitializedFork.law <;> assumption
