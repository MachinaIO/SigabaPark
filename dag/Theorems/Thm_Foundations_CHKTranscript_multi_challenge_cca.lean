import Definitions.Def_Foundations_CHKAbort

open Cslib Foundations Foundations.CHKTranscript 

theorem Foundations.CHKTranscript.multi_challenge_cca {I C S M K R : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S] [Fintype R] [Nonempty R] (setup : R → Setup I C S M K) (adv : R → Multi I C S M) (dummy : M) (Q : ℕ) (hQ : 0<Q)
    (bound : ∀ r, bounded (adv r) Q) (N : ℕ) (hN : Q≤N) :
    letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
    |acceptRate setup adv N-acceptRate setup adv 0| ≤
      Q*|2*abortRate (draw setup adv dummy Q)-1| + Q*otsSuccess (draw setup adv dummy Q) := by sorry
