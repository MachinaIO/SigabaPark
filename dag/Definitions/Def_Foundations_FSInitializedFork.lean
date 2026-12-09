import Definitions.Def_Foundations_FSBankFork

set_option maxRecDepth 8192

/-! # Fork law for the actual native signature bank in the ROM
The concrete coin sampler and simulated signing bank instantiate the banked
two-pass controller. Its exact law uses the stable simulated transcript distribution. -/
namespace Foundations.FSInitializedFork
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Probability
open FSSignatureReplay FSBankFork
private theorem fitKey (a b : Word) (n : ℕ) (ha : a.length≤n) (hb : b.length≤n) :
    (encodeTuple [a,b]).length≤4*n+2 := by simp [encodeTuple_cons,encodeTuple_nil];omega
private theorem fitCoins (k n : ℕ) (hk : k≤n) (s : Word) (hs : s∈(uniformWord k).support) :
    s.length≤n := (BitString.length_of_mem_support_uniformList hs).le.trans hk
private theorem fitClock (k n : ℕ) (hk : k≤n) : k≤4*n+2 := by omega
theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (A : Machine 2)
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
  let key : Word := encodeTuple [paramsWord R p,R.encY y]
  have fit : key.length≤4*n+2 := fitKey _ _ _ hw hy
  apply FSBankFork.reduction S B guest (encodeTuple [key]) (uniformWord A.time)
    (FSClockedReplay.bank p A (FSForgeExtraction.simSource p I y)) (fun c => encodeTuple [key,c])
    (FSSigningBank.decode p A.time) alg
  · exact (congrArg (fun M : Machine => M.run (encodeTuple [key])) hs).trans (seeded _ _ _ fit (fitClock _ _ ht))
  · intro c hc
    exact (congrArg (fun M : Machine => (M.run (encodeTuple [key,c])).map (FSSigningBank.decode p A.time)) hb).trans
      (FSSigningBank.decoded p I y A n hw hy hl c (fitCoins _ _ ht _ hc))
  · exact ok
end Foundations.FSInitializedFork
