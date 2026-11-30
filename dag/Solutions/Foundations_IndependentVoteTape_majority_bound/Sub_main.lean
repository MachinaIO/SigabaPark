import Definitions.Def_Foundations_IndependentVoteTape

open Foundations SigabaNeo Cslib MeasureTheory Foundations.IndependentVote Foundations.IndependentVoteTape

theorem solution (n k t : ℕ) (ht : 0<t) (cipher : (Fin k → Bool) → BlockCipher.Perms n)
    (key : Fin k → Bool) (u v : Finset (Fin n)) (s : Finset (Fin k)) (ε : ℝ) (hε : 0≤ε)
    (bias : (∫ x, miss (linearVote (cipher key) u v) (parity s key) x ∂uniform n) ≤ 1/2-ε) :
    (machine t).cost ≤ GGMHM.KM*(20*t+20)^2 ∧
    (Measure.pi (fun _ : Fin t => uniform n)).real
      {xs | (machine t).run (List.ofFn (fun i => linearVote (cipher key) u v (xs i))) ≠ PMF.pure [parity s key]} ≤
        Real.exp (-(t : ℝ)*ε^2/2) := by
  exact ⟨cost t,error n k t ht cipher key u v s ε hε bias⟩
