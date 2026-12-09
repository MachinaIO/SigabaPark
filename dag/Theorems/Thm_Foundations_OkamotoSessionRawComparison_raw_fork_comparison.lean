import Definitions.Def_Foundations_OkamotoSessionRawComparison

namespace Foundations.OkamotoSessionRawComparison
open SigabaNeo Cslib Cslib.Probability DLog OkamotoSingleActive OkamotoAdaptiveFork
open OkamotoSessionFork (F Challenge)
open SigmaNativeFinalResume
open scoped ENNReal

theorem raw_fork_comparison (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (p : SigmaProtocol.Params) (A : Machine 5)
    (t N T cap : ℕ) (hq : 2^p.chalLen≤P.q)
    (fits : ∀ w y,(encodeTuple [P.elt y.1.val,privateInput P p w y]).length≤cap) :
    let f := real P p A t N T cap
    let g := ideal P v p A t N T cap
    let att := SigmaSingleActive.final A (OkamotoSessionFork.codec P v p) (OkamotoSessionFork.check P v p)
    let ι := OkamotoSessionFork.embed P p hq
    |(attempt P ι att f true).toReal-(attempt P ι att g true).toReal|≤loss t A.time P.q ∧
      |(OkamotoActive.game ι (1:F P) att f true).toReal-(OkamotoActive.game ι (1:F P) att g true).toReal|≤loss t A.time P.q := by
  apply Foundations.OkamotoSessionRawComparison.compare <;> assumption

end Foundations.OkamotoSessionRawComparison
