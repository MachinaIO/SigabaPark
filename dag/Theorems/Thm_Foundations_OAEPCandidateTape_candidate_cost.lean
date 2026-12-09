import Definitions.Def_Foundations_OAEPCandidateTape

namespace Foundations.OAEPCandidateTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ROM


theorem candidate_cost : ∃ K d : ℕ,∀ g n,(machine g n).cost≤K*(n+1)^d := by
  sorry

end Foundations.OAEPCandidateTape
