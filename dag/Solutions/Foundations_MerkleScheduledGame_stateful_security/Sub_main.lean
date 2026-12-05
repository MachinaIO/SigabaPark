import Definitions.Def_Foundations_MerkleScheduledGame

open Foundations Foundations.MerkleScheduledGame Cslib Cslib.Probability.PMF MerkleDerivationGame MerkleIndexedForger
variable {I K S W C Coins : Type}

theorem solution [DecidableEq I] [Fintype I] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (fallback : K × S) (d : ℕ) (hd : 0<d)
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (U : K → User I K W C (Forgery I K W C))
    (slots : List (List I)) [NeZero (slots.length*d)] (depth : ∀ p∈slots,p.length=d) (uniq : slots.Nodup)
    (prf : PMF (Addr d I → Coins)) :
    let A := fun pk => schedule (U pk) slots
    let D := distinguish gen serial sign d slots.length verify A
    ((real gen serial sign d verify U slots prf) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (slots.length*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (slots.length*d) serial sign verify A) true).toReal := by
  exact Foundations.MerkleScheduledGame.security gen fallback d hd serial hinj sign verify U slots depth uniq prf
