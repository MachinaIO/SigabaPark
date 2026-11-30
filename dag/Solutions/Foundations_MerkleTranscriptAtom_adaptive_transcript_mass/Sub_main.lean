import Definitions.Def_Foundations_MerkleTranscriptAtom

open Foundations Foundations.MerkleTranscriptAtom Cslib IndexedSignatureTree MerkleTreeOracle MerkleIndexedForger MerkleTreePlantedNode
variable {I K S W C α : Type} [DecidableEq I]

theorem solution (keys : ℕ → K × S) (tree : Node I → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) α) (log : Log I W)
    (agree : ∀ u∈order log, keys ((order log).idxOf u)=tree u) (out : α) :
    (ProbOracleComp.runWith (logger (bySlot keys serial sign)) A []) (out,log) =
      (ProbOracleComp.runWith (logger (byNode tree serial sign)) A []) (out,log) := by
  exact Foundations.MerkleTranscriptAtom.pathAtom keys tree serial sign A log agree out
