import Definitions.Def_Foundations_FSDDHCost

/-! # Two clocked DDH tests for an adaptive masked ElGamal challenge
Both tests read raw DDH triples. Their summed distinguishing advantages bound
the left-or-right challenge advantage for the supplied native message stage
and continuation. At equal advantage the hybrid doubles the probability gap. -/
namespace Foundations.FSDDHAdvantage
open Cslib SigabaNeo DLog FSDDHMachine FSDDHExperiment
theorem bound (P : ZpParams) (z : ℕ) (M D : Machine) (messages : Messages P)
    (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) :
    Crypto.Game.advantage (FSElGamalDDH.real P messages (next P D) false)
      (FSElGamalDDH.real P messages (next P D) true) ≤
    Crypto.Game.advantage (decision P z M D false P.desc.ddhReal) (decision P z M D false P.desc.ddhIdeal) +
    Crypto.Game.advantage (decision P z M D true P.desc.ddhIdeal) (decision P z M D true P.desc.ddhReal) := by
  rw [← real P z M D messages hv ready fits false,← real P z M D messages hv ready fits true,
    ← erased P z M D messages hv ready fits]
  exact Crypto.Game.advantage_triangle _ _ _
end Foundations.FSDDHAdvantage
