import Definitions.Def_Foundations_MerkleLeafCoins
import Definitions.Def_Foundations_MerkleStatelessSecurity

/-! # Stateless Merkle security with fair-coin tape draws

Each honest signing request runs the bounded bit sampler. The real forgery
experiment preserves the birthday term and the indexed-signature loss. -/
namespace Foundations.MerkleCoinSecurity
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleIndexedForger MerkleTreeOracle
open MerkleScheduledGame MerklePrefixGame
open MerkleSlotExperiment MerkleBirthdayGame MerkleDerivationGame MerkleStatelessSecurity
variable {K S W C Coins : Type}

theorem security (w : ℕ) [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → Fin (2^w) → W → C)
    (verify : K → Fin (2^w) → W → C → Prop) (U : K → ProbOracleComp (Reply (Fin (2^w)) K W C) (Forgery (Fin (2^w)) K W C))
    (bounded : ∀ pk,ProbOracleComp.IsQueryBounded (U pk) Q) (prf : PMF (Addr d (Fin (2^w)) → Coins)) :
    let A := MerkleIndexedForger.stateless d U
    let D := distinguish gen serial sign d Q verify A
    ((eventGame gen serial sign d (fun pk => ProbOracleComp.simulate (MerkleLeafCoins.request w d) (U pk)) prf (fresh serial verify d)) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal +
      Q.choose 2 / ((2^w : ℕ):ℝ)^d := by
  intro A D
  have result := MerkleStatelessSecurity.security gen fallback d Q hd serial hinj sign verify U bounded prf
  apply le_trans (le_of_eq ?_) result
  congr 2
  unfold eventGame
  apply congrArg (PMF.bind (uniformOfFintype Coins));funext r
  apply congrArg (PMF.bind prf);funext tab
  simp only [MerklePrefixCoins.atomGame,attach,ProbOracleComp.runWith_map]
  rw [MerkleLeafCoins.simulation]
  rfl
end Foundations.MerkleCoinSecurity
