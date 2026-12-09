import Definitions.Def_Foundations_SigmaAndHonest

open SigabaNeo Foundations Foundations.SigmaShares Foundations.SigmaORView Foundations.SigmaAndHonest

/-- The joint law of the commitment and saved private state is the correctly reordered independent product. -/
theorem solution (u v a b j k : ℕ) (M N : Machine) (x y : Wd) (hx : x.length=u) (hy : y.length=v)
    (μ ν : PMF (Wd × Wd)) (ml : M.run x=μ.map report) (mr : N.run y=ν.map report)
    (sl : ∀ l∈μ.support,l.1.length=a ∧ l.2.length=j) (sr : ∀ r∈ν.support,r.1.length=b ∧ r.2.length=k) :
    (commit u v a b j k M N).M.run (encodeTuple [x,y]) = SigmaCompose.pair μ ν assembled := by
  exact Foundations.SigmaAndHonest.commit_run u v a b j k M N x y hx hy μ ν ml mr sl sr
