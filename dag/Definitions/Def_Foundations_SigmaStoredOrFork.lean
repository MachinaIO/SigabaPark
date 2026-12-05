import Definitions.Def_Foundations_IDSampledSecurity
import Definitions.Def_Foundations_SigmaOrClosedProbe

/-! The named verifier logs the actual OR commitment on its private tape. Both replay
responses are paired with the logged word before the XOR-share extractor is called. -/
namespace Foundations.SigmaStoredOrFork
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaOrClosedABI IDNamedFork
open SigmaOrClosedProbe (J)
open Classical in
theorem inversion {R : Relation} {p : Params} {V : Interface} (a : Branch R p V)
    (sound : SpecialSound R p V.impl) (A : Machine 1) (L : ℕ)
    (views : PMF ((R.Y × R.Y) × List Bool))
    (fit : ∀ s∈views.support,(encodeTuple [s.2,paramsWord (relation R R) p,(relation R R).encY s.1]).length≤L) :
    let ε := (IDNativeForkGame.game 1 (relation R R) p (J R p V) A views true).toReal
    ε^2-ε/2^p.chalLen ≤ (IDSampledSecurity.invert 1 L (relation R R) p (J R p V) A views true).toReal := by
  simpa only [Nat.cast_one,div_one] using IDSampledSecurity.security 1 L (relation R R) p (J R p V)
    (SigmaOrClosedSound.sound a a sound sound) A views fit
end Foundations.SigmaStoredOrFork
