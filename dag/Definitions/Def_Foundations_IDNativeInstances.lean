import Definitions.Def_Foundations_IDNativeForkGame
import Definitions.Def_Foundations_SchnorrNamedFork
import Definitions.Def_Foundations_GQSigmaStat
/-! # Native named-verifier games for discrete logarithms and RSA roots
A single slot specializes to direct impersonation. Both instantiations use the
compiled verifier and extractor, and accept arbitrary correlated public views. -/
namespace Foundations.IDNativeInstances
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNativeForkGame
theorem schnorr {r : ℕ} (P : DLog.ZpParams) (p : Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 1) (views : PMF ((Schnorr.rel P).Y × W)) :
    let R := Schnorr.rel P
    let J := SchnorrM.SchnorrImpl.impl P p t
    let ε := (game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal :=
  IDNativeForkGame.security _ p _ (Schnorr.specialSound_of_laws hv cap (SchnorrM.SchnorrImpl.laws _ _ hv cap)) A views
theorem direct (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (game 1 R p J A views true).toReal
    ε^2-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=1) R p J A)).bind (extractPass R p J) true).toReal := by
  simpa using IDNativeForkGame.security (r:=1) R p J hs A views
open GQSigmaProtocol in
theorem rsa {slots : ℕ} (p : Params) (k l r e : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (hz : 0<p.chalLen) (hh : p.chalLen≤k+1) (cap : 2^p.chalLen≤e) (hp : e.Prime)
    (A : Machine 1) (views : PMF ((R k (l*r) e hw).Y × W)) :
    let rel := R k (l*r) e hw
    let J := impl p k (l*r) e (p.secBits+1) hw
    let ε := (game slots rel p J A views true).toReal
    ε^2/slots-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=slots) rel p J A)).bind (extractPass rel p J) true).toReal :=
  IDNativeForkGame.security _ p _ (package p k l r e hl hr apart hw tight he hz hh cap hp).2.1 A views
end Foundations.IDNativeInstances
