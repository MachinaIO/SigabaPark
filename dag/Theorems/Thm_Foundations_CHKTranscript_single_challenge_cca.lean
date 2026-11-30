import Definitions.Def_Foundations_CHKBound

open Cslib Foundations Foundations.CHKTranscript 

theorem Foundations.CHKTranscript.single_challenge_cca {I C S M K R : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S] [Fintype R] [Nonempty R] (T : R → Tape I C S M K) :
    |success T false - 1/2| ≤ |success T true - 1/2| + otsSuccess T := by sorry
