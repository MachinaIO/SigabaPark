import Definitions.Def_Foundations_SAEPEuclideanDivision

namespace Foundations.SAEPEuclideanDivision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP


theorem tape_division_cost : ∃ C d : ℕ, ∀ L, timeBound kernel L≤C*(L+1)^d := by
  sorry

end Foundations.SAEPEuclideanDivision
