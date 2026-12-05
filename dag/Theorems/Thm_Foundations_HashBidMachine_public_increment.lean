import Definitions.Def_Foundations_HashBidMachine

open Cslib Foundations Foundations.HashBidMachine 

theorem Foundations.HashBidMachine.public_increment (q bound : ℕ) (hq : 1<q) : (increment q bound).cost ≤ costs q bound ∧
    ∀ x < q, ∀ digest : List Bool, digest.length ≤ bound →
      (increment q bound).run (layout q x digest) = PMF.pure (layout q ((1+x)%q) digest) := by sorry
