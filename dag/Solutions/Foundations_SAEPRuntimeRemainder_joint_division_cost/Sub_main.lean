import Definitions.Def_Foundations_SAEPRuntimeRemainder
namespace Foundations.SAEPRuntimeRemainder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP NumberKit ShamirQuotient
theorem _root_.solution : ∃ C d : ℕ,∀ W : ℕ,(CurveRemainder.remainder W).cost+(ShamirQuotient.machine W).cost ≤ C*(W+1)^d := by
  exact SAEPRuntimeRemainder.uniform 
end Foundations.SAEPRuntimeRemainder
