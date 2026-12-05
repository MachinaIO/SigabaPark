import Definitions.Def_Foundations_MerklePrefixCoins

open Foundations Foundations.MerklePrefixCoins Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleTreePlantedNode MerkleTranscriptAtom MerkleSlotKeys MerkleIndexedForger
variable {E I K S W C Coins α : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

theorem solution [Fintype E] [DecidableEq E] (code : List I → E) (gen : Coins → K × S) (fallback : K × S)
    {N : ℕ} [NeZero N] (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) (log : Log I W) (o : α)
    (cap : (order log).length≤N) (inj : Set.InjOn code (nodes log)) :
    ((uniformOfFintype (E → Coins)).bind fun t => atomGame (fun v => gen (t (code v))) serial sign A) (o,log) =
    ((uniformOfFintype (Fin N → Coins)).bind fun t =>
      let keys := pool gen fallback t
      ProbOracleComp.runWith (logger (bySlot keys serial sign)) (A (keys 0).1) []) (o,log) := by
  exact Foundations.MerklePrefixCoins.mixture code gen fallback serial sign A log o cap inj
