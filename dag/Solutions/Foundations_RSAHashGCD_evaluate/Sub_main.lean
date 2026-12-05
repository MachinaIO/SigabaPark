import Definitions.Def_Foundations_Impl_RSAHashGCD

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.RSAHashGCD

theorem solution (W a n : ℕ) (ha : a<2^W) (hn : n<2^W) (h1 : 1<n) :
    (machine W).run (toBits W a ++ toBits W n) = PMF.pure (toBits (2*W+2) (a.gcd n)) ∧
    (machine W).cost ≤ BezoutInverseMachine.bound W := by
  exact ⟨run_machine W a n ha hn h1,cost W⟩
