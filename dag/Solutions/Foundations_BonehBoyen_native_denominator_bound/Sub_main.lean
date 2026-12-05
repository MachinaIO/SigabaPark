import Definitions.Def_Foundations_BonehBoyenNativeDenominators

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NativeDenominators
open SigabaNeo SigabaNeo.Lattices.Algo Cslib AdaptiveForgery NativeForgery
open OnlineSchedule
variable {F : Type}

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign=(RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (D : PMF (Key g)) (gen : Signature.keyGen p I=D.map (wire g))
    (red : ∀ x ∈ D.support, CurvePoint.reduced g.curve x.H) (A : Machine 1) :
    prob (Signature.forgeExp p I (some Q) A) (Signature.StronglyWins p) ≤
      (1+((g.q-1 : ℕ):ℝ)/2^t)^Q * prob (queued g p I D Q A) (Signature.StronglyWins p) :=
  Foundations.BonehBoyen.NativeDenominators.strong g hv hq p I l t Q hi hl lens D gen red A
