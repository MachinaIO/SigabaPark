import Definitions.Def_Foundations_MerkleStatelessSecurity

open Foundations Foundations.MerkleStatelessSecurity Cslib Cslib.Probability.PMF MerkleBirthdayGame MerkleIndexedForger MerkleScheduledGame
open Foundations.MerkleDerivationGame (Addr distinguish experiment)
variable {K S W C Coins : Type}

theorem solution {q : ℕ} [NeZero q] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → Fin q → W → C)
    (verify : K → Fin q → W → C → Prop) (U : K → ProbOracleComp (Reply (Fin q) K W C) (Forgery (Fin q) K W C))
    (bounded : ∀ pk,ProbOracleComp.IsQueryBounded (U pk) Q) (prf : PMF (Addr d (Fin q) → Coins)) :
    let A := MerkleIndexedForger.stateless d U
    let D := distinguish gen serial sign d Q verify A
    ((eventGame gen serial sign d A prf (fresh serial verify d)) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal +
      Q.choose 2 / (q:ℝ)^d := by
  exact Foundations.MerkleStatelessSecurity.security gen fallback d Q hd serial hinj sign verify U bounded prf
