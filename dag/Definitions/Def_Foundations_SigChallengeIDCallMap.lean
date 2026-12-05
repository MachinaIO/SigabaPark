import Definitions.Def_Foundations_SigChallengeIDNativeSemantics

namespace Foundations.SigChallengeIDNativeSemantics
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)

theorem call_map {ops : ℕ} {U X : Type} (O : Fin ops × W → StateT U PMF W)
    (arg : Fin ops × W) (f : W → X) (u : U) :
    ProbOracleComp.runWith O ((ProbOracleComp.query arg).map f) u=(O arg u).map (fun r => (f r.1,r.2)) := by
  change ProbOracleComp.runWith O (f <$> ProbOracleComp.query arg) u=_
  rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
  rfl

end Foundations.SigChallengeIDNativeSemantics
