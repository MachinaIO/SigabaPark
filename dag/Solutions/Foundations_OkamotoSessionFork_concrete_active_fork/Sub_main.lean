import Definitions.Def_Foundations_OkamotoSessionCompare

namespace Foundations.OkamotoSessionFork
open SigabaNeo Cslib DLog OkamotoSingleActive OkamotoAdaptiveFork

theorem _root_.solution (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (p : SigmaProtocol.Params)
    (bound : 2^p.chalLen≤P.q) (M : Machine 5) (t k : ℕ) :
    let ι := embed P p bound
    let A := SigmaSingleActive.final M (codec P v p) (check P v p)
    let probe := realProbe P v p (algorithms P p t) M (input P)
    let ε := (attempt P ι A probe true).toReal
    let δ := loss t M.time P.q
    (ε^2-ε/2^p.chalLen-2*δ)*(1-1/(P.q:ℝ))≤
      (OkamotoSingleSampled.sampledGame P v ι A probe k true).toReal+δ+loss k 1 P.q := by
  apply Foundations.OkamotoSessionFork.security <;> first | assumption

end Foundations.OkamotoSessionFork
