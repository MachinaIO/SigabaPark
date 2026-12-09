import Definitions.Def_Foundations_LinearSampleVote

open Foundations SigabaNeo Cslib Foundations.LinearSampleVote Foundations.IndependentVote Foundations.GGMHM MeasureTheory

theorem solution (n k t : ℕ) (ht : 0<t) (cipher : (Fin k → Bool) → BlockCipher.Perms n)
    (key : Fin k → Bool) (u v : Finset (Fin n)) (s : Finset (Fin k)) (ε : ℝ) (hε : 0≤ε)
    (bias : 1/2+ε ≤ (uniform n).real {x | linearVote (cipher key) u v x=parity s key}) :
    let ms := mask u++mask v
    (machine ms t).cost≤KM*((12*(2*n)+30)*(t+1))^2 ∧
    1-Real.exp (-(t:ℝ)*ε^2/2) ≤ (Measure.pi (fun _ : Fin t => uniform n)).real
      {xs | (machine ms t).run (List.ofFn (fun i => pair (xs i) (cipher key (xs i)))).flatten=PMF.pure [parity s key]} := by
  exact LinearSampleVote.success n k t ht cipher key u v s ε hε bias
