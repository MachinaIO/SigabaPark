import Definitions.Def_Foundations_GaloisBlockIntegrity

open Foundations
open SigabaNeo Cslib GaloisPRFObserver GaloisBlockQueries Probability.PMF
open Foundations.GaloisBlockIntegrity

theorem solution (s k : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    {L : ℕ} (B Q : ℕ) (ask : Ask L) (submit : Submit) :
    let a := observer B ask submit Q []
    let q := Q*(L+2)+2
    (∀ key x, BlockCipher.enc (params s k) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (round s k I key x))) ∧ a.IsQueryBounded q ∧
    prob (realGame (keyed s k I) B Q ask submit) (·=true) ≤
      |observed (keyed s k I) a-observed permutations a| + (q.choose 2 : ℝ)/2^128 + ((B+1 : ℕ) : ℝ)/2^128 := by
  exact GaloisBlockIntegrity.integrity s k I hc B Q ask submit
