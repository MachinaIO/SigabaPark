import Definitions.Def_Foundations_SigmaParsedExtractionCost

namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaSchedule
open SigmaBookRetryMass (Chal Continue)
open SigmaBookSnapshot (Q Log)

theorem _root_.solution {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (q : Q) (s : Log) (k : Continue) (old : Chal p.chalLen) (K : ℕ) (bound : K≤2^p.chalLen)
    (ht : u.t.length=V.commit) (hz : u.z.length=V.response) (ok : Accepting p V.impl u.y u.t (List.ofFn old) u.z) :
    let g := avg (rate p V u q s k)
    let price := SigmaSessionCoupling.price K (2^p.chalLen) g
    g*price≤2 ∧ ((K:ℝ)≤price ∨ 1≤(((replay p V u q s k old).map (valid (R:=R) u.y)) true).toReal*price) := by
  apply Foundations.SigmaParsedWitness.charge <;> assumption

end Foundations.SigmaParsedWitness
