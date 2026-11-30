import Definitions.Def_Foundations_MerkleDerivationGame

open Foundations Foundations.MerkleDerivationGame Cslib Cslib.Probability.PMF MerkleSlotExperiment MerkleSlotExtraction
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype I] [Fintype Coins] [Nonempty Coins]

theorem solution (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) (prf : PMF (Addr d I → Coins)) :
    let D := distinguish gen serial sign d Q verify A
    let U := uniformOfFintype (Addr d I → Coins)
    ((scheme gen serial sign d Q verify A prf) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment U D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal := by
  exact Foundations.MerkleDerivationGame.security gen fallback d Q hd serial hinj sign verify A prf
