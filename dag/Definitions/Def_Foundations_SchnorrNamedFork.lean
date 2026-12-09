import Definitions.Def_Foundations_IDNamedFork
import Definitions.Def_Foundations_Schnorr_Machines
/-! # Named-verifier replay for the compiled Schnorr protocol
The adversary supplies its commitment via an oracle call, then names the verifier
whose response should be checked. Both passes use the same private coin word. -/
namespace Foundations.SchnorrNamedFork
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork
theorem security {r : ℕ} (P : DLog.ZpParams) (p : Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 1) (views : PMF ((Schnorr.rel P).Y × W)) :
    let R := Schnorr.rel P
    let J := SchnorrM.SchnorrImpl.impl P p t
    let run := pass (r:=r) R p J A
    let first := seeds A views
    let ε := (Forking.accept first run true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork first run).bind (extractPass R p J) true).toReal :=
  IDNamedFork.security _ p _ (Schnorr.specialSound_of_laws hv cap (SchnorrM.SchnorrImpl.laws _ _ hv cap)) A views
end Foundations.SchnorrNamedFork
