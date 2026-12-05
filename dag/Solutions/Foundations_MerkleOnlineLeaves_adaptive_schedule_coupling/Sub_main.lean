import Definitions.Def_Foundations_MerkleOnlineLeaves

open Foundations Foundations.MerkleOnlineLeaves Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleScheduledGame MerkleTreeOracle
variable {I K W C α σ : Type} [Fintype I] [Nonempty I]

theorem solution (d : ℕ) (A : User I K W C α) (Q : ℕ)
    (O : (q : W × List I) → σ → PMF (PathSig K C × σ)) (st : σ) :
    ProbOracleComp.runWith O (online d A Q) st =
      (iid (uniformOfFintype (Fin d → I)) Q).bind fun t =>
        ProbOracleComp.runWith O (schedule A (paths t)) st := by
  exact Foundations.MerkleOnlineLeaves.coupling d A Q O st
