import Definitions.Def_Foundations_FSSigningBank

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay RevocationTree.Batch
open Probability Probability.PMF FSSimPacket
open Foundations.FSSigningBank

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (A : Machine 2)
    (n : ℕ) (hw : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) (seed : Word)
    (hs : seed.length≤n) :
    let M := sampler (I.machine Alg.simulate) n p.chalLen
    let key := encodeTuple [SigmaProtocol.paramsWord R p,R.encY y]
    ((bankM M n A.time).run (encodeTuple [key,seed])).map (FSSigningBank.decode p A.time)=
      FSClockedReplay.bank p A (FSForgeExtraction.simSource p I y) := by
  apply FSSigningBank.decoded <;> assumption
