import Definitions.Def_Foundations_MerkleBirthdayGame

open Foundations Foundations.MerkleBirthdayGame Cslib Cslib.Probability.PMF MerkleOnlineLeaves MerkleScheduledGame MerkleDerivationGame
variable {K S W C Coins : Type} [Fintype Coins] [Nonempty Coins] {q : ℕ} [NeZero q]

theorem solution (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I q → W → C)
    (verify : K → I q → W → C → Prop) (U : Client q K W C) (prf : PMF (Addr d (I q) → Coins)) :
    let A := fun pk => online d (U pk) Q
    let D := distinguish gen serial sign d Q verify A
    ((eventGame gen serial sign d A prf (fresh serial verify d)) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal +
      Q.choose 2 / (q:ℝ)^d := by
  exact Foundations.MerkleBirthdayGame.security gen fallback d Q hd serial hinj sign verify U prf
