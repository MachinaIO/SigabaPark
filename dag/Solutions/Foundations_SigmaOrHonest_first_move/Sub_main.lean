import Definitions.Def_Foundations_SigmaOrHonest

open SigabaNeo Foundations Foundations.SigmaShares Foundations.SigmaORView Foundations.SigmaOrHonest
open Cslib

/-- A fair-bit honest OR first move supports either witness branch and saves the simulated share and both branch states privately. -/
theorem solution (left : Bool) (u v h a b j k : ℕ) (M N : Machine) (x y : Wd)
    (hx : x.length=u) (hy : y.length=v) (μ ν : Wd → PMF (Wd × Wd))
    (ml : ∀ d,d.length=h → M.run (localLeft left x d)=(μ d).map report)
    (mr : ∀ d,d.length=h → N.run (localRight left y d)=(ν d).map report)
    (sl : ∀ d,d.length=h → ∀ l∈(μ d).support,l.1.length=a ∧ l.2.length=j)
    (sr : ∀ d,d.length=h → ∀ r∈(ν d).support,r.1.length=b ∧ r.2.length=k) :
    (commit left u v h a b j k M N).M.run (encodeTuple [x,y])=
      (uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν d) (packed d) := by
  exact Foundations.SigmaOrHonest.run_commit left u v h a b j k M N x y hx hy μ ν ml mr sl sr
