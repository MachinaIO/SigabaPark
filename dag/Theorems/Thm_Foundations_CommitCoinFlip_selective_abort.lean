import Definitions.Def_Foundations_CipherWordTest
import Definitions.Def_Foundations_Commitment

open Foundations SigabaNeo Cslib.Probability.PMF CipherFixedQuery

theorem Foundations.CommitCoinFlip.selective_abort (p : Commitment.Params) (im : Impl Commitment.sig)
    (hc : Commitment.Correct p im) (hm : Commitment.IsMsg p [false]) (want : Bool) :
    let gate := eqTest [want] 1
    let game := (Commitment.setup p im).bind fun pp =>
      (Commitment.commit p im pp [false]).bind fun co =>
      (uniformOfFintype Bool).bind fun b =>
      (gate.run [b]).bind fun decision =>
      if decision = [true] then
        (Commitment.verify p im pp [false] co.1 co.2).map fun ok => if ok then some b else none
      else PMF.pure none
    gate.cost ≤ eqBudget 1 1 ∧
      game (some want) = 1/2 ∧ game none = 1/2 ∧ game (some (!want)) = 0 := by
  sorry
